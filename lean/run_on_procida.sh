#!/usr/bin/env bash
set -euo pipefail

if [ -n "${SLURM_SUBMIT_DIR:-}" ] && [ -f "$SLURM_SUBMIT_DIR/lakefile.toml" ]; then
  SCRIPT_DIR="$SLURM_SUBMIT_DIR"
elif [ -f "$PWD/lakefile.toml" ]; then
  SCRIPT_DIR="$PWD"
else
  SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
fi
cd "$SCRIPT_DIR"

export PATH="/usr/local/bin:/usr/bin:/bin:$HOME/.elan/bin:$PATH"
if [ -d "$HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin" ]; then
  export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin:$PATH"
fi

DEPS_DIR="${LEAN_DEPS_DIR:-$SCRIPT_DIR/.lake/packages}"
if [ ! -d "$DEPS_DIR" ]; then
  echo "ERROR: Mathlib dependency directory not found."
  echo "Run 'lake exe cache get && lake build' or set LEAN_DEPS_DIR to the .lake/packages path."
  exit 1
fi

if [ ! -e "$SCRIPT_DIR/.lake/packages" ]; then
  mkdir -p "$SCRIPT_DIR/.lake"
  ln -s "$DEPS_DIR" "$SCRIPT_DIR/.lake/packages"
fi

MATHLIB_REV="$(python3 -c '
import json
m = json.load(open("lake-manifest.json", encoding="utf-8"))
for p in m.get("packages", []):
    if p.get("name") == "mathlib":
        print(p.get("rev", "unknown"))
        break
')"

if [ -d "$DEPS_DIR/mathlib/.git" ]; then
  ACTUAL_MATHLIB_REV="$(git -C "$DEPS_DIR/mathlib" rev-parse HEAD)"
  if [ "$ACTUAL_MATHLIB_REV" != "$MATHLIB_REV" ]; then
    echo "ERROR: Installed Mathlib rev ($ACTUAL_MATHLIB_REV) != manifest rev ($MATHLIB_REV)."
    exit 1
  fi
fi

BUILD_LIB="$SCRIPT_DIR/.lake/build/lib/lean"
mkdir -p "$BUILD_LIB"
export LEAN_PATH="$BUILD_LIB:$(printf "%s:" "$DEPS_DIR"/*/.lake/build/lib/lean)"

MODULES=(
  LHSBounds
  Extendibility
  LinearShrinking
  UPBFamily
  ConcreteSteeringAndFaces
  ConcreteExtendibility
  NoisyIcoBridge
  BoundEntangledSteering
)

LEAN_FILES=(
  LHSBounds.lean
  Extendibility.lean
  LinearShrinking.lean
  UPBFamily.lean
  ConcreteSteeringAndFaces.lean
  ConcreteExtendibility.lean
  NoisyIcoBridge.lean
  BoundEntangledSteering.lean
  Audit.lean
  Closure.lean
)

echo "============================================================"
echo "BoundEntangledSteering Clean-Room Replay, Axiom & Kernel Check"
echo "============================================================"
echo "Date UTC:    $(date -u +%Y-%m-%dT%H:%M:%SZ)"
echo "Lean:        $(lean --version)"
echo "Lake:        $(lake --version)"
echo "Toolchain:   $(cat lean-toolchain)"
echo "Mathlib rev: $MATHLIB_REV"
echo ""

echo "=== [0/7] Git working-tree check ==="
if git rev-parse --is-inside-work-tree >/dev/null 2>&1; then
  DIRTY="$(git status --short -- "$SCRIPT_DIR")"
  if [ -n "$DIRTY" ]; then
    echo "ERROR: Uncommitted modifications detected in Lean source tree:"
    echo "$DIRTY"
    exit 1
  fi
  echo "PASS: Clean git working tree (HEAD=$(git rev-parse HEAD))."
else
  echo "PASS: Standalone clean-room source directory (no .git repository)."
fi
echo ""

echo "=== [1/7] Forbidden token scan ==="
if grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b' \
    LHSBounds.lean Extendibility.lean LinearShrinking.lean UPBFamily.lean \
    ConcreteSteeringAndFaces.lean ConcreteExtendibility.lean NoisyIcoBridge.lean \
    BoundEntangledSteering.lean Audit.lean; then
  echo "ERROR: Forbidden token detected!"
  exit 1
else
  echo "PASS: Zero forbidden tokens across all library and audit Lean files."
fi
echo ""

echo "=== [2/7] Line counts ==="
wc -l "${LEAN_FILES[@]}"
echo ""

echo "=== [3/7] Clean elaboration of all modules (zero errors, zero warnings) ==="
rm -rf "$BUILD_LIB"/*.olean "$BUILD_LIB"/*.ilean "$BUILD_LIB"/*.c
BUILD_LOG="$(mktemp)"
AUDIT_OUT=""
trap 'rm -f "$BUILD_LOG" "${AUDIT_OUT:-}"' EXIT
for mod in "${MODULES[@]}"; do
  echo "--- Building ${mod}.lean ---"
  lean -j"${SLURM_CPUS_PER_TASK:-4}" -o "$BUILD_LIB/${mod}.olean" "${mod}.lean" 2>&1 | tee -a "$BUILD_LOG"
done
if grep -qE '(^|: )(error|warning):' "$BUILD_LOG"; then
  echo "ERROR: Warnings or errors detected during clean elaboration!"
  exit 1
fi
echo "PASS: All ${#MODULES[@]} modules elaborated with 0 errors and 0 warnings."
echo ""

echo "=== [4/7] Running Audit.lean (#print axioms on 100% of public theorems & lemmas) ==="
AUDIT_OUT="$(mktemp)"
lean Audit.lean > "$AUDIT_OUT" 2>&1
cat "$AUDIT_OUT"
python3 - "$AUDIT_OUT" << 'PY'
import re, sys

lib_files = [
    "LHSBounds.lean",
    "Extendibility.lean",
    "LinearShrinking.lean",
    "UPBFamily.lean",
    "ConcreteSteeringAndFaces.lean",
    "ConcreteExtendibility.lean",
    "NoisyIcoBridge.lean",
    "BoundEntangledSteering.lean",
]

expected = set()
for path in lib_files:
    ns_stack = []
    for raw in open(path, encoding="utf-8"):
        line = raw.strip()
        m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.]+)\b", line)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = re.match(r"^end\s+([A-Za-z0-9_.]+)\b", line)
        if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
            ns_stack.pop()
            continue
        if re.match(r"^(private|protected)\s+", line):
            continue
        m_decl = re.match(r"^(?:@\[[^\]]+\]\s*)*(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)(?=\s|$|\(|\[|\{|:)", line)
        if m_decl:
            name = m_decl.group(1)
            full = ".".join(ns_stack + [name]) if ns_stack else name
            expected.add(full)

txt = open(sys.argv[1], encoding="utf-8").read()
allowed = {"propext", "Classical.choice", "Quot.sound"}
audited = set()
bad = []
# Join wrapped lines (Lean wraps long #print axioms lists with leading spaces)
joined = re.sub(r"\n[ \t]+", " ", txt)
for line in joined.splitlines():
    s = line.strip()
    if not s:
        continue
    m1 = re.match(r"^'(.+)' does not depend on any axioms$", s)
    m2 = re.match(r"^'(.+)' depends on axioms: \[([^\]]+)\]$", s)
    if m1:
        audited.add(m1.group(1))
    elif m2:
        audited.add(m2.group(1))
        axs = {a.strip() for a in m2.group(2).split(",")}
        if not axs.issubset(allowed):
            bad.append((m2.group(1), sorted(axs - allowed)))
    elif "error:" in s or "warning:" in s:
        bad.append(("DIAGNOSTIC", s))

missing = sorted(expected - audited)
extra = sorted(audited - expected)
print(f"Verified {len(audited)} declarations in Audit.lean (Expected: {len(expected)}, Missing: {len(missing)}, Extra: {len(extra)}).")
if missing:
    print("MISSING:", missing)
if extra:
    print("EXTRA:", extra)
if len(audited) == 0 or bad or missing or extra:
    print("FAIL:", bad)
    sys.exit(1)
print("PASS: 100% coverage (Missing: 0, Extra: 0) and ONLY standard Lean axioms (propext, Classical.choice, Quot.sound).")
PY
rm -f "$AUDIT_OUT"
echo ""

echo "=== [5/7] Kernel Constant-Closure Audit (Closure.lean) ==="
lean Closure.lean
echo ""

echo "=== [6/7] Independent kernel replay via lake env leanchecker --verbose ==="
for mod in "${MODULES[@]}"; do
  echo "--- lake env leanchecker --verbose ${mod} ---"
  lake env leanchecker --verbose "${mod}"
done
echo ""

echo "=== [7/7] SHA-256 Manifest of all Lean inputs ==="
sha256sum lean-toolchain lakefile.toml lake-manifest.json NOTICE.md \
  "${LEAN_FILES[@]}" run_on_procida.sh
echo "============================================================"
echo "ALL CHECKS PASSED (EXIT 0)"
echo "============================================================"
