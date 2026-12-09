#!/usr/bin/env python3
"""Generate publication-quality vector PDF figures for ARR-2026-7R7V1N2Y1K877A8T (v2)."""
from __future__ import annotations

import pathlib
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "grid.linestyle": "--",
    "figure.dpi": 300,
})

OUT_DIR = pathlib.Path(__file__).resolve().parent.parent / "figures"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def S_vn(mat: np.ndarray) -> float:
    ev = np.linalg.eigvalsh(mat)
    ev = ev[ev > 1e-15]
    return float(-np.sum(ev * np.log(ev)))


def H_sh(p: np.ndarray) -> float:
    p = p[p > 1e-15]
    return float(-np.sum(p * np.log(p)))


def make_fig1() -> None:
    states = [(b1, b2, b3) for b1 in (0, 1) for b2 in (0, 1) for b3 in (0, 1)]
    def bits(b):
        b1, b2, b3 = b
        return [b1, b1, b2, b2, b3, b3, b1, b1 ^ b2, b2 ^ b3, b3]
    HE = np.diag([0.375 * sum(bits(s)) for s in states])
    L = np.zeros((8, 8))
    for i in range(8):
        for j in range(8):
            if sum(u != v for u, v in zip(bits(states[i]), bits(states[j]))) == 4:
                L[i, j] = -1.0
        L[i, i] = 3.0

    t_vals = np.geomspace(2.0, 500.0, 45)
    dPR, dE0, Iw1s, Iw2s, Sdists = [], [], [], [], []
    for t in t_vals:
        ev, vecs = np.linalg.eigh(HE + t * L)
        psi = vecs[:, 0]
        if psi[0] < 0:
            psi = -psi
        PR = 1.0 / np.sum(psi**4)
        dPR.append(8.0 - PR)
        dE0.append(15.0 / 8.0 - ev[0])
        T = psi.reshape(2, 2, 2)
        P = np.abs(T)**2
        S12 = 0.0
        Sdist = 0.0
        for b2 in (0, 1):
            M = T[:, b2, :]
            sv = np.linalg.svd(M, compute_uv=False)
            w = sv**2
            S12 += H_sh(w)
            pb = float(np.sum(w))
            if pb > 1e-15:
                Sdist += pb * H_sh(w / pb)
        S23 = H_sh(P.sum(axis=1).flatten())
        S2 = H_sh(P.sum(axis=2).flatten())
        S13 = H_sh(P.sum(axis=(0, 1)).flatten())
        S24 = H_sh(P.sum(axis=(1, 2)).flatten())
        Iw1s.append(max(S12 + S23 - S2 - S13, 1e-16))
        Iw2s.append(max(S13 + S24 - S23, 1e-16))
        Sdists.append(max(Sdist, 1e-16))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.6, 3.8))
    ax1.loglog(t_vals, dE0, "o", ms=3.5, color="#1f4e79", label=r"$E_0(\infty) - E_0(t)$ (exact ED)")
    ax1.loglog(t_vals, (207.0 / 512.0) / t_vals, "-", lw=1.6, color="#1f4e79", label=r"$\frac{207}{512}\,t^{-1}$ (Thm. 3.2)")
    ax1.loglog(t_vals, dPR, "s", ms=3.5, color="#b5332a", label=r"$8 - \mathrm{PR}(t)$ (exact ED)")
    ax1.loglog(t_vals, (405.0 / 64.0) / (t_vals**2), "--", lw=1.6, color="#b5332a", label=r"$\frac{405}{64}\,t^{-2}$ (Thm. 3.2)")
    ax1.set_xlabel(r"Mixing strength $t_{\mathrm{mix}}$ ($g = 1$)")
    ax1.set_ylabel("Deviation from uniform limit")
    ax1.set_title("(a) Ground-state energy & PR scaling on $Q_3$")
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92)

    ax2.loglog(t_vals, Iw1s, "o", ms=3.5, color="#1b7837", label=r"$I_{w=1}(t)$ (exact ED)")
    ax2.loglog(t_vals, (9.0 / 2048.0) / (t_vals**2), "-", lw=1.6, color="#1b7837", label=r"$\frac{9}{2048}\,t^{-2}$")
    ax2.loglog(t_vals, Sdists, "^", ms=3.5, color="#762a83", label=r"$S_{\mathrm{dist}}(1..2)$ (exact ED)")
    ax2.loglog(t_vals, (81.0 / 16777216.0) / (t_vals**4) * np.log((16777216.0 * np.e * (t_vals**4)) / 81.0),
               "-.", lw=1.4, color="#762a83", label=r"$\frac{81}{2^{24} t^4}\ln\!\left(\frac{2^{24} e\, t^4}{81}\right)$")
    ax2.loglog(t_vals, Iw2s, "s", ms=3.5, color="#d95f02", label=r"$I_{w=2}(t)$ (exact ED)")
    ax2.loglog(t_vals, (729.0 / 8388608.0) / (t_vals**4), "--", lw=1.6, color="#d95f02", label=r"$\frac{729}{2^{23}}\,t^{-4}$")
    ax2.axhline(1.0 / 3.0, color="#1b7837", ls=":", lw=1.1, label=r"$\mathbb{E}_{\mathrm{Haar}}[I_{w=1}] = 1/3$")
    ax2.axhline(43.0 / 840.0, color="#d95f02", ls=":", lw=1.1, label=r"$\mathbb{E}_{\mathrm{Haar}}[I_{w=2}] = 43/840$")
    ax2.set_xlabel(r"Mixing strength $t_{\mathrm{mix}}$ ($g = 1$)")
    ax2.set_ylabel("Entropy / CMI (nats)")
    ax2.set_ylim(1e-16, 1.5)
    ax2.set_title("(b) Exact CMI & distillable asymptotics vs. Haar")
    ax2.legend(loc="lower left", ncol=2, fontsize=6.8, frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(OUT_DIR / "fig1_v1_asymptotics.pdf", bbox_inches="tight")
    plt.close(fig)


def partial_trace(rho: np.ndarray, dims: list[int], keep: list[int]) -> np.ndarray:
    n = len(dims)
    keep = list(keep)
    trace_out = [i for i in range(n) if i not in keep]
    reshaped = rho.reshape(dims + dims)
    perm = keep + trace_out + [i + n for i in keep] + [i + n for i in trace_out]
    reshaped = reshaped.transpose(perm)
    d_keep = int(np.prod([dims[i] for i in keep])) if keep else 1
    d_tr = int(np.prod([dims[i] for i in trace_out])) if trace_out else 1
    reshaped = reshaped.reshape(d_keep, d_tr, d_keep, d_tr)
    return np.einsum("ikjk->ij", reshaped)


def kron_op(L: int, ops: dict[int, np.ndarray]) -> np.ndarray:
    I2 = np.eye(2, dtype=float)
    M = np.array([[1.0]])
    for i in range(L):
        M = np.kron(M, ops.get(i, I2))
    return M


def make_fig2() -> None:
    sx = np.array([[0.0, 1.0], [1.0, 0.0]])
    sz = np.array([[1.0, 0.0], [0.0, -1.0]])
    H_had = np.array([[1.0, 1.0], [1.0, -1.0]]) / np.sqrt(2.0)

    def build_H_KS(L: int, g: float) -> np.ndarray:
        H = (g**2 / 4.0) * (3 * L + 1) * np.eye(1 << L)
        for p in range(L):
            coeff = 3 if (p == 0 or p == L - 1) else 2
            H -= (g**2 / 4.0) * coeff * kron_op(L, {p: sx})
        for p in range(L - 1):
            H -= (g**2 / 4.0) * kron_op(L, {p: sx, p + 1: sx})
        for p in range(L):
            H -= (1.0 / g**2) * kron_op(L, {p: sz})
        return H

    def S_center(psi: np.ndarray, L: int, a: int, b: int, center: str) -> float:
        bdry = []
        if center in ("E", "M"):
            if a > 0:
                bdry.append(a - 1)
            if b < L - 1:
                bdry.append(b + 1)
        vec = psi.copy()
        if center == "E" and bdry:
            vec = kron_op(L, {i: H_had for i in bdry}) @ vec
        interior = list(range(a, b + 1))
        keep = sorted(interior + bdry)
        rho_k = partial_trace(np.outer(vec, vec), [2] * L, keep)
        if not bdry:
            return S_vn(rho_k)
        pos = {s: i for i, s in enumerate(keep)}
        bpos = [pos[s] for s in bdry]
        ipos = [pos[s] for s in interior]
        k = len(keep)
        rk = rho_k.reshape([2] * k + [2] * k)
        perm = bpos + ipos + [p + k for p in bpos] + [p + k for p in ipos]
        rk = rk.transpose(perm).reshape(1 << len(bdry), 1 << len(interior), 1 << len(bdry), 1 << len(interior))
        return sum(S_vn(rk[al, :, al, :]) for al in range(1 << len(bdry)))

    gs = np.linspace(0.45, 2.0, 40)
    IT, IE, IM = [], [], []
    for g in gs:
        _, vecs = np.linalg.eigh(build_H_KS(4, g))
        psi0 = vecs[:, 0]
        vals = {}
        for c in ("T", "E", "M"):
            sAB = S_center(psi0, 4, 0, 2, c)
            sBC = S_center(psi0, 4, 1, 3, c)
            sB = S_center(psi0, 4, 1, 2, c)
            vals[c] = max(sAB + sBC - sB, 1e-16)
        IT.append(vals["T"])
        IE.append(vals["E"])
        IM.append(vals["M"])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.6, 3.8))
    ax1.semilogy(gs, IT, "-", lw=2.0, color="#1f4e79", label=r"Trivial center $I^{(T)}(A:C|B)$")
    ax1.semilogy(gs, IE, "--", lw=1.8, color="#b5332a", label=r"Electric center $I^{(E)}(A:C|B)$")
    ax1.semilogy(gs, IM, "-.", lw=1.8, color="#1b7837", label=r"Magnetic center $I^{(M)}(A:C|B)$")
    ax1.set_xlabel(r"Gauge coupling $g$ ($L = 4$, $A=\{0\}, B=\{1,2\}, C=\{3\}$)")
    ax1.set_ylabel("Algebraic CMI (nats)")
    ax1.set_ylim(1e-15, 1e-3)
    ax1.set_title(r"(a) $\mathbb{Z}_2$ Kogut--Susskind ladder: center suppression")
    ax1.legend(loc="lower center", frameon=True, framealpha=0.92)

    # Panel (b): Exact witness values in units of ln 2
    labels = [
        r"$|\mathrm{GHZ}_Z\rangle$",
        r"$|\mathrm{GHZ}_X\rangle$",
        r"Double-Bell" "\n" r"($L=5$)",
        r"$Z$-Classical" "\n" r"($L=5$)",
        r"Non-comm." "\n" r"($|\psi_E\rangle$)",
    ]
    x = np.arange(len(labels))
    w = 0.25
    vals_T = [1.0, 1.0, 4.0, 2.0, 0.0]
    vals_E = [0.0, 1.0, 2.0, 2.0, 0.0]
    vals_M = [1.0, 0.0, 2.0, 0.0, 0.0]
    ax2.bar(x[:4] - w, vals_T[:4], width=w, color="#1f4e79", label=r"$I^{(T)}/\ln 2$")
    ax2.bar(x[:4], vals_E[:4], width=w, color="#b5332a", label=r"$I^{(E)}/\ln 2$")
    ax2.bar(x[:4] + w, vals_M[:4], width=w, color="#1b7837", label=r"$I^{(M)}/\ln 2$")
    ax2.bar([x[4]], [-1.0], width=0.45, color="#762a83", label=r"$I_{\mathrm{alg}}(\mathcal{M}_1,\mathcal{M}_2)/\ln 2$")
    ax2.axhline(0.0, color="black", lw=0.8)
    ax2.set_xticks(x)
    ax2.set_xticklabels(labels, fontsize=8.0)
    ax2.set_ylabel(r"Exact CMI in units of $\ln 2$")
    ax2.set_ylim(-1.4, 4.5)
    ax2.set_title("(b) Exact center-choice collapse & SSA violation")
    ax2.legend(loc="upper left", fontsize=7.5, frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(OUT_DIR / "fig2_center_choice_ks.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> None:
    def fib(n: int) -> int:
        a, b = 0, 1
        for _ in range(n):
            a, b = b, a + b
        return a

    phi = (1.0 + np.sqrt(5.0)) / 2.0
    P_inf = (2.0 + np.sqrt(5.0)) / 5.0

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.6, 3.8))
    colors = {4: "#1f4e79", 6: "#1b7837", 8: "#d95f02", 12: "#762a83"}
    for L, col in colors.items():
        ks = np.arange(1, L)
        D = fib(L + 2)
        Ps = [1.0 - 2.0 * (fib(k + 1) * fib(k) * fib(L - k + 1) * fib(L - k)) / (D * D) for k in ks]
        ax1.plot(ks / L, Ps, "o-", ms=4.0, lw=1.4, color=col, label=rf"$L={L}\;(D=F_{{{L+2}}}={D})$")
    ax1.axhline(P_inf, color="black", ls="--", lw=1.2, label=r"Bulk limit $P_\infty = \frac{2+\sqrt{5}}{5}$")
    ax1.axhline(1.0, color="#888888", ls=":", lw=1.0, label=r"Rectangular limit ($P=1$, v1)")
    ax1.set_xlabel(r"Normalized cut position $k / L$")
    ax1.set_ylabel(r"Exact Rényi-2 purity $P_2(L, k)$")
    ax1.set_ylim(0.75, 1.02)
    ax1.set_title(r"(a) Universal Fibonacci cut purity at $|u_L\rangle$")
    ax1.legend(loc="lower center", fontsize=7.5, frameon=True, framealpha=0.92)

    # Panel (b): Exact CMI(w) via exact 2x2 / 4x4 compressed Gram matrices (scales effortlessly to w=1..10!)
    ws = np.arange(1, 10)
    cmis = []
    for w in ws:
        L = w + 2
        D = fib(L + 2)
        # S(AB) = S(BC): cut k = L-1 (or k=1), exact rank-2 eigenvalues from det = F_2 F_1 F_L F_{L-1} / D^2
        det_ab = (fib(2) * fib(1) * fib(L) * fib(L - 1)) / (D * D)
        disc = np.sqrt(max(1.0 - 4.0 * det_ab, 0.0))
        w1, w2 = 0.5 * (1.0 + disc), 0.5 * (1.0 - disc)
        s_ab = H_sh(np.array([w1, w2]))
        # S(B): exact 4x4 Gram matrix G_B(w)
        if w == 1:
            a, b, c = 2.0, 1.0, 1.0
        else:
            a, b, c = float(fib(w + 2)), float(fib(w + 1)), float(fib(w))
        G = np.array([[a, b, b, c], [b, b, c, c], [b, c, b, c], [c, c, c, c]]) / float(D)
        s_b = S_vn(G)
        cmis.append(2.0 * s_ab - s_b)

    cmis = np.array(cmis)
    ax2.semilogy(ws, cmis, "o-", ms=5.0, lw=1.6, color="#b5332a", label=r"Exact $I(A:C|B)$ at $|u_{w+2}\rangle$")
    # Reference asymptotic slope phi^{-4w} anchored at w=5
    ref = cmis[4] * (phi ** (-4.0 * (ws - 5.0)))
    ax2.semilogy(ws, ref, "--", lw=1.4, color="#1f4e79", label=r"Asymptotic slope $\propto \phi^{-4w}$")
    ax2.set_xlabel(r"Interior buffer width $w = |B|$ ($L = w + 2$)")
    ax2.set_ylabel(r"Uniform-state CMI $I(A:C|B)$ (nats)")
    ax2.set_xticks(ws)
    ax2.set_title(r"(b) Exponential non-Markovian decay on $\Gamma_L$")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(OUT_DIR / "fig3_fibonacci_fusion.pdf", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated all 3 vector PDF figures in", OUT_DIR)
