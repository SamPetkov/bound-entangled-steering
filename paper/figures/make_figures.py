"""Generate publication-ready vector PDF figures for the bound-entangled steering manuscript.

Author: Samuil Petkov.
Uses Tol colorblind-safe categorical palette paired with distinct line styles,
clean print serif typography, zero chart clutter, and exact rational parameters.
"""
import math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

FIG_DIR = Path(__file__).resolve().parent

# Tol colorblind-safe categorical palette
C_BLUE = "#0077BB"
C_TEAL = "#009988"
C_ORANGE = "#EE7733"
C_RED = "#CC3311"
C_MAGENTA = "#EE3377"
C_GREY = "#555555"

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["Times New Roman", "Nimbus Roman", "DejaVu Serif", "Computer Modern Roman"],
    "mathtext.fontset": "stix",
    "font.size": 9.5,
    "axes.labelsize": 10.0,
    "axes.titlesize": 10.2,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.6,
    "ytick.labelsize": 8.6,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.linewidth": 0.85,
    "axes.grid": False,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})


def make_fig1():
    # Exact verified values for S_ico
    W_AB = 811484092072211892278025279675039759835641476272751887783577 / 1168110568241404531390122610210981112351140959988612165068591336
    W_BA = 309185815487466824126635945125204840333283407647244425141 / 587287789158620236304598258980162361825852243699694230366408
    lam_opt = 3198151598 / 357357637
    lam_int = 9.0
    eps0 = 1e-5
    eps_opt_BA = W_BA / (W_BA + (2.0 / 3.0) * lam_opt)
    eps_int_BA = W_BA / (W_BA + (2.0 / 3.0) * lam_int)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 3.95), gridspec_kw={"width_ratios": [1.14, 1.0]})

    # Panel (a): White-noise steering witness W(rho_eps)
    eps = np.linspace(0.0, 1.25e-4, 500)
    y_AB_opt = (1 - eps) * W_AB - (2.0 / 3.0) * lam_opt * eps
    y_BA_opt = (1 - eps) * W_BA - (2.0 / 3.0) * lam_opt * eps
    y_BA_int = (1 - eps) * W_BA - (2.0 / 3.0) * lam_int * eps

    ax1.axvspan(eps0 * 1e5, eps_opt_BA * 1e5, color=C_TEAL, alpha=0.14,
                label=r"Certified bilateral 2-ext. & bidir. steerable")
    ax1.axhline(0.0, color="black", lw=0.75, ls="-")
    ax1.axvline(eps0 * 1e5, color=C_TEAL, lw=1.2, ls="--")
    ax1.axvline(eps_opt_BA * 1e5, color=C_RED, lw=1.1, ls=":")

    ax1.plot(eps * 1e5, y_AB_opt * 1e4, color=C_BLUE, lw=1.85, ls="-",
             label=r"$W_{A\to B}(\rho_\epsilon)$ ($\Lambda_{\min}$)")
    ax1.plot(eps * 1e5, y_BA_opt * 1e4, color=C_RED, lw=1.85, ls="-.",
             label=r"$W_{B\to A}(\rho_\epsilon)$ ($\Lambda_{\min}$)")
    ax1.plot(eps * 1e5, y_BA_int * 1e4, color=C_ORANGE, lw=1.5, ls="--",
             label=r"$W_{B\to A}(\rho_\epsilon)$ ($\Lambda = 9$)")

    ax1.annotate(r"$\epsilon_0 = 10^{-5}$" + "\n(exact $27{\\times}27$ PD)",
                 xy=(1.0, 4.65), xytext=(2.1, 6.25),
                 fontsize=7.7, color=C_TEAL,
                 arrowprops=dict(arrowstyle="->", color=C_TEAL, lw=0.85))
    ax1.annotate(r"$\epsilon_{\max}^{\mathrm{opt}} \approx 8.823\times 10^{-5}$",
                 xy=(eps_opt_BA * 1e5, 0.0), xytext=(6.2, -1.65),
                 fontsize=7.6, color=C_RED, ha="center",
                 arrowprops=dict(arrowstyle="->", color=C_RED, lw=0.85))

    # Inset zooming near eps = 8.823e-5
    ax_in = ax1.inset_axes([0.55, 0.53, 0.42, 0.36])
    ez = np.linspace(8.72e-5, 8.86e-5, 200)
    ax_in.axhline(0.0, color="black", lw=0.6)
    ax_in.plot(ez * 1e5, ((1 - ez) * W_BA - (2.0 / 3.0) * lam_opt * ez) * 1e6, color=C_RED, lw=1.4, ls="-.")
    ax_in.plot(ez * 1e5, ((1 - ez) * W_BA - (2.0 / 3.0) * lam_int * ez) * 1e6, color=C_ORANGE, lw=1.25, ls="--")
    ax_in.axvline(8.823, color=C_GREY, lw=0.7, ls=":")
    w_opt_pt = ((1 - 8.823e-5) * W_BA - (2.0 / 3.0) * lam_opt * 8.823e-5) * 1e6
    w_int_pt = ((1 - 8.823e-5) * W_BA - (2.0 / 3.0) * lam_int * 8.823e-5) * 1e6
    ax_in.scatter([8.823, 8.823], [w_opt_pt, w_int_pt], color=[C_RED, C_ORANGE], s=20, zorder=5)
    ax_in.set_xlim(8.72, 8.86)
    ax_in.set_ylim(-4.6, 4.2)
    ax_in.set_title(r"Boundary $\epsilon=8.823\times 10^{-5}$", fontsize=7.3, pad=2)
    ax_in.set_ylabel(r"$W\times 10^6$", fontsize=7.1, labelpad=1)
    ax_in.tick_params(labelsize=6.9)
    ax_in.spines["top"].set_visible(True)
    ax_in.spines["right"].set_visible(True)

    ax1.set_xlim(0.0, 12.5)
    ax1.set_ylim(-2.6, 7.8)
    ax1.set_xlabel(r"White-noise fraction $\epsilon \times 10^{5}$")
    ax1.set_ylabel(r"Steering witness $W_{\mathrm{6ray}}(\rho_\epsilon) \times 10^{4}$")
    ax1.set_title(r"(a) Steering window of $\rho_\epsilon = (1-\epsilon)S_{\mathrm{ico}} + \epsilon I_9/9$")
    ax1.legend(loc="lower left", frameon=False, fontsize=7.5)

    # Panel (b): Certified phase diagram across log epsilon
    ax2.set_xscale("log")
    ax2.barh(2.2, 7e-10 - 1e-11, left=1e-11, height=0.55, color=C_RED, alpha=0.85, edgecolor="black", lw=0.6)
    ax2.barh(2.2, 1e-5 - 7e-10, left=7e-10, height=0.55, color="#E2E2E2", hatch="///", edgecolor=C_GREY, lw=0.6)
    ax2.barh(2.2, 2e-3 - 1e-5, left=1e-5, height=0.55, color=C_TEAL, alpha=0.82, edgecolor="black", lw=0.6)

    ax2.barh(1.1, eps_opt_BA - 1e-11, left=1e-11, height=0.55, color=C_BLUE, alpha=0.84, edgecolor="black", lw=0.6)
    ax2.barh(1.1, 2e-3 - eps_opt_BA, left=eps_opt_BA, height=0.55, color="#F3F3F3", edgecolor=C_GREY, lw=0.6)

    ax2.axvspan(1e-5, eps_opt_BA, color=C_ORANGE, alpha=0.20, zorder=0)
    ax2.axvline(7e-10, color=C_RED, lw=1.0, ls=":")
    ax2.axvline(1e-5, color=C_TEAL, lw=1.1, ls="--")
    ax2.axvline(eps_opt_BA, color=C_BLUE, lw=1.1, ls="--")

    ax2.text(8.5e-11, 2.2, "Not 2-ext.\n(Thm. 4)", ha="center", va="center", color="white", fontsize=7.3, fontweight="bold")
    ax2.text(8.5e-8, 2.2, "open\ntransition", ha="center", va="center", color="#222222", fontsize=7.3,
             bbox=dict(facecolor="white", edgecolor="none", alpha=0.85, pad=1.4))
    ax2.text(2.0e-4, 2.2, "Strict PD bilat.\n2-ext. (Thm. 5)", ha="center", va="center", color="white", fontsize=7.3, fontweight="bold")
    ax2.text(6.0e-8, 1.1, r"Bidirectionally 1-copy steerable ($W_{\mathrm{6ray}} > 0$)",
             ha="center", va="center", color="white", fontsize=7.3, fontweight="bold")
    ax2.text(4.8e-4, 1.1, "unwitnessed\nby $W_{\\mathrm{6ray}}$", ha="center", va="center", color="#444444", fontsize=7.0)

    ax2.annotate(r"Thm. 5 overlap:" + "\n" + r"$[10^{-5},\,8.823\times 10^{-5})$",
                 xy=(2.8e-5, 2.54), xytext=(6.0e-8, 3.04),
                 fontsize=7.9, fontweight="bold", color="#994400",
                 arrowprops=dict(arrowstyle="->", color="#994400", lw=0.9))
    ax2.text(9.0e-10, 0.45, r"$7\times 10^{-10}$", ha="left", va="top", fontsize=7.5, color=C_RED)
    ax2.text(9.0e-6, 0.45, r"$10^{-5}$", ha="right", va="top", fontsize=7.5, color=C_TEAL)
    ax2.text(eps_opt_BA * 1.18, 0.45, r"$8.82\times 10^{-5}$", ha="left", va="top", fontsize=7.5, color=C_BLUE)

    ax2.set_xlim(1e-11, 2e-3)
    ax2.set_ylim(0.15, 3.45)
    ax2.set_yticks([1.1, 2.2])
    ax2.set_yticklabels(["1-Copy\nSteering", "Bilateral\n2-Ext."])
    ax2.set_xlabel(r"White-noise fraction $\epsilon$ (log scale)")
    ax2.set_title(r"(b) Certified phase diagram across $\epsilon \in [10^{-11}, 2\times 10^{-3}]$")

    fig.tight_layout(w_pad=2.1)
    out = FIG_DIR / "fig1_noisy_ico_window.pdf"
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {out}")


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 3.95), gridspec_kw={"width_ratios": [1.04, 1.04]})

    # Panel (a): Continuous 1-parameter UPB family t > 0
    t = np.linspace(0.25, 3.0, 500)
    detG = t**4 / (16.0 * (t**2 + 1.0) * (3.0 * t**4 + 3.0 * t**2 + 1.0))
    m1B = t**4 / (4.0 * (t**2 + 1.0)**3)
    m1A = t**4 / (4.0 * (t**2 + 1.0) * (2.0 * t**2 + 1.0)**2)
    m3 = t**8 / (64.0 * (t**2 + 1.0)**6 * (2.0 * t**2 + 1.0)**2)

    ax1.semilogy(t, m1B, color=C_BLUE, lw=1.85, ls="-", label=r"$\Delta_1^{(B)}(t) = \frac{t^4}{4(t^2+1)^3}$")
    ax1.semilogy(t, m1A, color=C_TEAL, lw=1.85, ls="--", label=r"$\Delta_1^{(A)}(t) = \frac{t^4}{4(t^2+1)(2t^2+1)^2}$")
    ax1.semilogy(t, detG, color=C_ORANGE, lw=1.95, ls="-", label=r"$\det G(t) = \frac{t^4}{16(t^2+1)(3t^4+3t^2+1)}$")
    ax1.semilogy(t, m3, color=C_MAGENTA, lw=1.6, ls="-.", label=r"$\Delta_3(t) = \frac{t^8}{64(t^2+1)^6(2t^2+1)^2}$")

    for tv in [1.0, 14.0 / 11.0, math.sqrt((1.0 + math.sqrt(5.0)) / 2.0)]:
        ax1.axvline(tv, color=C_GREY, lw=0.7, ls=":", zorder=1)
        dg = tv**4 / (16.0 * (tv**2 + 1.0) * (3.0 * tv**4 + 3.0 * tv**2 + 1.0))
        ax1.scatter([tv], [dg], color=C_RED, s=24, zorder=5)

    ax1.text(0.95, 1.35e-1, r"$t=1$", ha="right", fontsize=7.7, color="#222222")
    ax1.annotate(r"$\mathrm{UPB}_{14/11}$ ($14/11\approx 1.2727$)" + "\n" + r"& Pyramid ($\sqrt{\varphi}\approx 1.2720$)",
                 xy=(14.0 / 11.0, 4.6e-3), xytext=(1.58, 9.5e-2),
                 fontsize=7.4, color="#222222",
                 arrowprops=dict(arrowstyle="->", color=C_GREY, lw=0.8))

    ax1.set_xlim(0.25, 3.0)
    ax1.set_ylim(1e-10, 5e-1)
    ax1.set_xlabel(r"Unfiltered 5-cycle UPB parameter $t > 0$")
    ax1.set_ylabel("Exact invariant value (log scale)")
    ax1.set_title(r"(a) Bilateral 2-ext. minors & $\det G(t) > 0$ (Thm. 8)")
    ax1.legend(loc="lower right", frameon=False, fontsize=7.4)

    # Panel (b): Face PSD margins vs eta
    def build_upb(U5, V5):
        rho = np.eye(9)
        for u, v in zip(U5, V5):
            uv = np.kron(u, v)
            rho -= np.outer(uv, uv) / np.dot(uv, uv)
        return rho / 4.0

    t14 = 14.0 / 11.0
    U14 = [np.array([1, 0, 0.0]), np.array([0, -1, t14]), np.array([t14, t14, 1.0]),
           np.array([-1, 0, t14]), np.array([0, 1, 0.0])]
    V14 = [U14[0], U14[3], U14[1], U14[4], U14[2]]
    rho_14 = build_upb(U14, V14)

    Ut = [np.array([1, 0, 0.0]), np.array([0, 0, 1.0]), np.array([1, -1, 0.0]),
          np.array([0, 1, -1.0]), np.array([1, 1, 1.0])]
    Vt = [np.array([1, -1, 0.0]), np.array([0, 1, -1.0]), np.array([0, 0, 1.0]),
          np.array([1, 0, 0.0]), np.array([1, 1, 1.0])]
    rho_t = build_upb(Ut, Vt)

    R120 = np.array([[120, -54, 26], [0, -107, -42], [0, 0, 130]], dtype=float)
    G120 = np.linalg.inv(R120).T
    GG = np.kron(G120, G120)
    rho_ico = GG @ rho_14 @ GG.T
    rho_ico /= np.trace(rho_ico)

    def L_rho(rho, M):
        return np.einsum("ab,acbd->cd", M.T, rho.reshape(3, 3, 3, 3))

    def margin_v0_perp(rho_m, e, v0_vec):
        a = math.sqrt(e + (1.0 - e) / 3.0)
        b = math.sqrt((1.0 - e) / 3.0)
        F = np.array([[a * a, a * b, 0.0], [a * b, b * b, 0.0], [0.0, 0.0, b * b]])
        rhoB = L_rho(rho_m, np.eye(3))
        S = (L_rho(rho_m, F) - ((1.0 - e) / 3.0) * rhoB) / e
        v0n = v0_vec / np.linalg.norm(v0_vec)
        return np.linalg.eigvalsh(S + 10.0 * np.outer(v0n, v0n))[0]

    def min_eig_Pu0(rho, e):
        Pu0 = np.diag([1.0, 0.0, 0.0])
        rhoB = L_rho(rho, np.eye(3))
        S = (L_rho(rho, Pu0) - ((1.0 - e) / 3.0) * rhoB) / e
        return np.linalg.eigvalsh(S)[0]

    etas = np.linspace(0.60, 0.995, 300)
    eta_star = 48829.0 / 51529.0

    for label, rho, v0, col, ls in [
        (r"$\mathrm{Tiles}$", rho_t, np.array([1.0, -1.0, 0.0]), C_BLUE, "-"),
        (r"$\mathrm{UPB}_{14/11}$", rho_14, np.array([1.0, 0.0, 0.0]), C_TEAL, "--"),
        (r"$S_{\mathrm{ico}}$", rho_ico, np.array([1.0, 0.0, 0.0]), C_RED, "-."),
    ]:
        m_face = [margin_v0_perp(rho, e, v0) for e in etas]
        ax2.plot(etas, m_face, color=col, lw=1.85, ls=ls,
                 label=f"{label}: " + r"$\lambda_{\min}^{\perp}(L_\chi(F_\pm))$")

    m_pu0 = [min_eig_Pu0(rho_14, e) for e in etas]
    ax2.plot(etas, m_pu0, color=C_ORANGE, lw=1.65, ls=":",
             label=r"$\mathrm{UPB}_{14/11}$: $\lambda_{\min}(L_\chi(P_{u_0})) < 0$")

    ax2.axhline(0.0, color="black", lw=0.75)
    ax2.axvline(eta_star, color=C_MAGENTA, lw=1.2, ls="--")
    ax2.annotate(r"$\eta^* = \frac{48829}{51529} \approx 0.9476$" + "\n(exact Thm. 7 cert.)",
                 xy=(eta_star, 0.070), xytext=(0.65, 0.132),
                 fontsize=7.6, color=C_MAGENTA,
                 arrowprops=dict(arrowstyle="->", color=C_MAGENTA, lw=0.85))

    ax2.set_xlim(0.60, 1.00)
    ax2.set_ylim(-0.125, 0.178)
    ax2.set_xlabel(r"Linear shrinking factor $\eta$")
    ax2.set_ylabel(r"Signed PSD margin of $L_{\chi(\eta)}(\cdot)$")
    ax2.set_title(r"(b) Real rank-2 / complex rank-1 face $F_\pm$ vs. $P_{u_0}$ (Thms. 6–7)")
    ax2.legend(loc="lower right", bbox_to_anchor=(0.83, 0.01), frameon=False, fontsize=7.3)

    fig.tight_layout(w_pad=2.1)
    out = FIG_DIR / "fig2_upb_family_and_faces.pdf"
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {out}")


if __name__ == "__main__":
    make_fig1()
    make_fig2()
