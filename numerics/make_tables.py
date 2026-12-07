#!/usr/bin/env python3
"""
Generate the LaTeX tables of the numerical experiments section from the CSV files
written by run_experiments.py (results/wave-conv/*.csv, results/wave-3d/*.csv).

  python3 make_tables.py [--results results] [--outdir tables]

Writes tables/tab_*.tex, each containing only the tabular environment (the paper
supplies \\begin{table}, caption and label).
"""
import argparse
import csv
import os
from math import log, isnan

ERRS = {
    "err_rho":  r"$\|\rho^e-\rho_h\|_{\Omh(T)}$",
    "err_u":    r"$\|\bu^e-\bu_h\|_{\Omh(T)}$",      # velocity at the final time (not used in the paper)
    "err_bnd":  r"$\|\rho^e-\rho_h\|_{\dsQ}$",
    "err_l2l2": r"$\|\bU^e-\bU_h\|_{\Qh}$",
}
DATUM = {"exact": r"$\rho^e$", "physical": r"$0$", "bvc": r"BVC", "bvc2": r"BVC$_2$"}


def load(path):
    if not os.path.exists(path):
        return None
    rows = list(csv.DictReader(open(path)))
    for r in rows:
        r["lvl"] = int(r["lvl"])
        for k in list(r):
            if k.startswith("err") or k.startswith("eoc"):
                r[k] = float(r[k])
    return rows


def fmt(v):
    if v is None or isnan(v):
        return ""
    m, e = f"{v:.2e}".split("e")
    return f"{m}e{int(e):d}"


def fmt_eoc(v):
    return "" if v is None or isnan(v) else f"{v:.2f}"


def eocs(rows, key):
    out = []
    for i, r in enumerate(rows):
        if i == 0 or rows[i - 1][key] <= 0 or r[key] <= 0:
            out.append(float("nan"))
        else:
            out.append(log(rows[i - 1][key] / r[key]) / log(2))
    return out


def grouped_table(groups, keys, lmin=1, lmax=99, first_col="", extra_head=None):
    """
    groups: list of (label, rows). One block of rows per group, columns lvl + (err, eoc) per key.
    """
    ncol = 2 + 2 * len(keys)
    lines = [r"\begin{tabular}{l c " + " ".join("r r" for _ in keys) + "}", r"\toprule"]
    head = f"{first_col} & $\\ell$ & " + " & ".join(f"{ERRS[k]} & eoc" for k in keys) + r" \\"
    lines.append(head)
    if extra_head:
        lines.append(extra_head)
    lines.append(r"\midrule")
    for gi, (label, rows) in enumerate(groups):
        if rows is None:
            lines.append(f"{label} & \\multicolumn{{{ncol - 1}}}{{c}}{{(missing)}} \\\\")
            continue
        rows = [r for r in rows if lmin <= r["lvl"] <= lmax]
        eo = {k: eocs(rows, k) for k in keys}
        for i, r in enumerate(rows):
            cells = [label if i == 0 else "", str(r["lvl"])]
            for k in keys:
                cells += [fmt(r[k]), fmt_eoc(eo[k][i])]
            lines.append(" & ".join(cells) + r" \\")
        if gi < len(groups) - 1:
            lines.append(r"\midrule")
    lines += [r"\bottomrule", r"\end{tabular}"]
    return "\n".join(lines) + "\n"


def side_by_side_table(blocks, keys, lmin=1, lmax=99):
    """
    blocks: list of (block_label, [(col_label, rows), ...]) -- rows of one block share the levels;
    the column groups (col_label) are printed side by side, each with (err, eoc) per key.
    """
    cols = blocks[0][1]
    ng = len(cols)
    nk = len(keys)
    spec = "l c " + " ".join("r r" * nk for _ in cols)
    lines = [r"\begin{tabular}{" + spec + "}", r"\toprule"]
    lines.append(" & & " + " & ".join(f"\\multicolumn{{{2 * nk}}}{{c}}{{{cl}}}" for cl, _ in cols) + r" \\")
    lines.append(" ".join(f"\\cmidrule(lr){{{3 + 2 * nk * i}-{2 + 2 * nk * (i + 1)}}}" for i in range(ng)))
    lines.append(" & $\\ell$ & " + " & ".join(" & ".join(f"{ERRS[k]} & eoc" for k in keys) for _ in cols) + r" \\")
    lines.append(r"\midrule")
    for bi, (blabel, bcols) in enumerate(blocks):
        levels = sorted({r["lvl"] for _, rows in bcols if rows for r in rows if lmin <= r["lvl"] <= lmax})
        per = []
        for _, rows in bcols:
            rows = [r for r in (rows or []) if lmin <= r["lvl"] <= lmax]
            per.append((rows, {k: eocs(rows, k) for k in keys}))
        for li, lvl in enumerate(levels):
            cells = [blabel if li == 0 else "", str(lvl)]
            for rows, eo in per:
                idx = [i for i, r in enumerate(rows) if r["lvl"] == lvl]
                if idx:
                    i = idx[0]
                    for k in keys:
                        cells += [fmt(rows[i][k]), fmt_eoc(eo[k][i])]
                else:
                    cells += [""] * (2 * nk)
            lines.append(" & ".join(cells) + r" \\")
        if bi < len(blocks) - 1:
            lines.append(r"\midrule")
    lines += [r"\bottomrule", r"\end{tabular}"]
    return "\n".join(lines) + "\n"


def p1_ho_table(R, lmin):
    """
    Table of the paper for k = 2, 3 on the P1 geometry: data (E), (P), (B) as row blocks,
    k = 2 and k = 3 side by side with the three error quantities each.
    """
    keys = ["err_rho", "err_l2l2", "err_bnd"]
    short = {"err_rho": r"$\|e_\rho\|_{\Omh(T)}$", "err_l2l2": r"$\|e_U\|_{\Qh}$", "err_bnd": r"$\|e_\rho\|_{\dsQ}$"}
    head = " & ".join(f"{short[k]} & eoc" for k in keys)
    lines = [r"\begin{tabular}{@{}lc*{6}{rr}@{}}", r"\toprule",
             r" & & \multicolumn{6}{c}{$k=2$} & \multicolumn{6}{c}{$k=3$} \\",
             r"\cmidrule(lr){3-8} \cmidrule(lr){9-14}",
             f"Datum & $\\ell$ & {head} & {head} \\\\"]

    def block(label, datum, cols, comment=""):
        per = []
        for k in (2, 3):
            rows = [r for r in (R(f"k{k}_p1_{datum}") or []) if r["lvl"] >= lmin]
            per.append((rows, {q: eocs(rows, q) for q in keys}))
        for i, r in enumerate(per[0][0]):
            cells = []
            for rows, eo in per:
                if "err_rho" in cols:
                    for q in keys:
                        cells += [fmt(rows[i][q]), fmt_eoc(eo[q][i])]
                else:
                    cells += [r"\multicolumn{4}{c}{---}", fmt(rows[i]["err_bnd"]), fmt_eoc(eo["err_bnd"][i])]
            lines.append(comment + (label + " " if i == 0 else "") + f"& {r['lvl']} & " + " & ".join(cells) + r" \\")

    for j, (label, datum) in enumerate((("(E)", "exact"), ("(P)", "physical"), ("(B)", "bvc"))):
        lines.append(r"\midrule")
        block(label, datum, keys)
    lines += [r"\bottomrule", r"\end{tabular}"]
    return "\n".join(lines)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--results", default="results")
    ap.add_argument("--outdir", default="tables")
    ap.add_argument("--lmin", type=int, default=2,
                    help="coarsest level shown (level 1, 4 elements per direction, is omitted by default)")
    args = ap.parse_args()
    os.makedirs(args.outdir, exist_ok=True)
    R = lambda name: load(os.path.join(args.results, "wave-conv", name + ".csv"))
    R3 = lambda name: load(os.path.join(args.results, "wave-3d", name + ".csv"))

    def write(name, s):
        with open(os.path.join(args.outdir, name + ".tex"), "w") as f:
            f.write(s)
        print("wrote", name)

    # (a) k = 1, P1 geometry: exact extended datum vs physical datum
    write("tab_k1_p1", grouped_table(
        [(r"$\rho_D^h=\rho^e$", R("k1_p1_exact")), (r"$\rho_D^h=0$", R("k1_p1_physical"))],
        ["err_rho", "err_l2l2", "err_bnd"], first_col="datum", lmin=args.lmin))

    # (b) k = 2, 3 on the P1 geometry: exact / physical / boundary value correction
    write("tab_p1_ho", p1_ho_table(R, args.lmin))

    # (c) isoparametric geometry, physical datum
    write("tab_iso", grouped_table(
        [(f"$k={k}$", R(f"k{k}_iso_physical")) for k in (1, 2, 3)],
        ["err_rho", "err_l2l2", "err_bnd"], first_col="", lmin=args.lmin))

    # (d) 3D sphere
    write("tab_3d", grouped_table(
        [(r"$\rho_D^h=\rho^e$", R3("sphere_k1_p1_exact")), (r"$\rho_D^h=0$", R3("sphere_k1_p1_physical"))],
        ["err_rho", "err_l2l2", "err_bnd"], first_col="datum", lmin=args.lmin))


if __name__ == "__main__":
    main()
