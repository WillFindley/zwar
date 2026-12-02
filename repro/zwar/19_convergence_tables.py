#!/usr/bin/env python3
"""LaTeX tables for the convergence analysis (paper Section 5 and Appendix A).

Reads the outputs of 11, 15, 16 and 18 and writes
  outputs/tables/tab_convergence.tex   summary by benchmark group (Table "convergence")
  outputs/tables/tab_forecast.tex      forecasts: argmax alpha by design and outcome,
                                       with exposure / rate persistence (Table "forecast")
  outputs/tables/tab_expert.tex        expert top-100 lists (Table "expert")
  outputs/tables/app_benchmarks.tex    every benchmark (Appendix "benchmarks")
Run after 16_alpha_convergence.py and 18_implied_alpha.py.
"""
import csv
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import OUT, ROOT  # noqa: E402

TAB = os.path.join(OUT, "tables")
os.makedirs(TAB, exist_ok=True)


def read(name):
    with open(os.path.join(OUT, name), newline="") as fh:
        return list(csv.DictReader(fh))


def f3(x):
    return f"{float(x):.3f}"


def fa(x):
    x = float(x)
    return f"{x:.2f}"


def interval(lo, hi):
    return f"[{float(lo):.2f}, {float(hi):.2f}]"


def ireg(r):
    v = r.get("implied_alpha_star", "")
    if v in ("", "nan"):
        return "---"
    v, lo, hi = float(v), r.get("implied_alpha_star_lo", ""), r.get("implied_alpha_star_hi", "")
    if v < -2:
        return "$<-2$"
    s = f"${v:.2f}$"
    try:
        lo, hi = float(lo), float(hi)
        if hi - lo < 4:
            s = f"${v:.2f}$ $[{lo:.2f}, {hi:.2f}]$"
    except ValueError:
        pass
    return s


conv = read("alpha_convergence.csv")
head = [r for r in conv if r["in_headline"] == "1"]

# ---------------------------------------------------------------- summary text
summ = open(os.path.join(OUT, "alpha_convergence_summary.txt")).read()


def grp(label):
    m = re.search(r"^\s*%s\s+n=\s*(\d+)\s+median argmax ([\d.]+) \(IQR ([\d.]+)-([\d.]+)\); intervals containing "
                  r"0\.2: (\d+)/\d+, containing 0\.5: (\d+)/\d+; m\(0\.2\) > m\(0\.5\) in (\d+)/\d+ \(CI excludes 0 "
                  r"in favour of 0\.2: (\d+), of 0\.5: (\d+)\); m\(0\.2\) > m\(0\) in (\d+)/\d+ \(CI > 0: (\d+), < 0: (\d+)\)"
                  % re.escape(label), summ, re.M)
    return m.groups()


def regret(label):
    i = summ.index("Regret of a fixed alpha")
    block = summ[i:]
    m = re.search(r"^\s*%s\s+n=\s*\d+\s+minimax-regret alpha ([\d.]+) \(max regret ([\d.]+)\); min-mean-regret alpha "
                  r"([\d.]+) \(mean regret ([\d.]+)\).*?\n\s+(.*?)\(mean/max regret\)" % re.escape(label), block, re.M | re.S)
    mm, mx, mn, mean, vals = m.groups()
    d = dict(re.findall(r"a=([\d.]+)\s+([\d.]+/[\d.]+)", vals))
    return mm, mn, d


groups = [("Judgments of finished careers", "judgment"), ("Concurrent season honors", "concurrent"),
          ("Forecasts, hitters", "forecast-hitters"), ("Forecasts, pitchers", "forecast-pitchers"),
          ("All benchmarks", "all career-value")]
lines = [r"\begin{table}[htbp]", r"\centering",
         r"\caption{Summary of the $42$ benchmarks by group. $\hat\alpha$: exponent maximizing each benchmark's metric "
         r"on a $0.05$ grid (median and interquartile range across benchmarks). ``Interval contains'': number of "
         r"benchmarks whose 95\% bootstrap interval for $\hat\alpha$ contains $\tfrac15$ / $\tfrac12$. "
         r"``$\tfrac15$ vs.\ $\tfrac12$'' and ``$\tfrac15$ vs.\ $0$'': number of benchmarks on which $\alpha = \tfrac15$ "
         r"scores higher, with the number of 95\% bootstrap intervals for the difference that exclude zero in favor of "
         r"$\tfrac15$ / against it in parentheses. Regret is the shortfall of a fixed exponent from each benchmark's best "
         r"exponent, in AUC or Spearman units (mean / maximum over the group). The pennant-race estimates (Table~\ref{tab:gamma}) give $\alpha = 0.14$--$0.23$.}",
         r"\label{tab:convergence}", r"\footnotesize", r"\resizebox{\textwidth}{!}{%",
         r"\begin{tabular}{@{}lrcccccccc@{}}", r"\toprule",
         r" & & & \multicolumn{2}{c}{\textbf{Interval contains}} & & & \multicolumn{3}{c}{\textbf{Regret (mean / max)}} \\",
         r"\cmidrule(lr){4-5} \cmidrule(lr){8-10}",
         r"\textbf{Group} & $n$ & $\hat\alpha$ median (IQR) & $\tfrac15$ & $\tfrac12$ & $\tfrac15$ vs.\ $\tfrac12$ & "
         r"$\tfrac15$ vs.\ $0$ & $\alpha = 0$ & $\alpha = \tfrac15$ & $\alpha = \tfrac12$ \\", r"\midrule"]
for label, key in groups:
    n, med, q1, q3, in2, in5, g25, s25, s52, g20, s20, s02 = grp(key)
    mm, mn, d = regret(key)

    def rg(a):
        mean, mx = d[a].split("/")
        return f"{float(mean):.4f} / {float(mx):.4f}"
    if key == "all career-value":
        lines.append(r"\midrule")
    lines.append(f"{label} & {n} & {float(med):.2f} ({float(q1):.2f}--{float(q3):.2f}) & {in2} & {in5} & "
                 f"{g25} ({s25} / {s52}) & {g20} ({s20} / {s02}) & {rg('0')} & {rg('0.2')} & {rg('0.5')} \\\\")
mmr = {k: regret(k)[:2] for _, k in groups}
mmtxt = (r" Regret-minimizing exponents (minimax / min-mean): judgments " + " / ".join(mmr["judgment"])
         + "; concurrent honors " + " / ".join(mmr["concurrent"]) + "; forecasts, hitters "
         + " / ".join(mmr["forecast-hitters"]) + "; forecasts, pitchers " + " / ".join(mmr["forecast-pitchers"])
         + "; all benchmarks " + " / ".join(mmr["all career-value"])
         + " (min-mean tied at 0.10--0.15 to four decimal places).")
lines[2] = lines[2][:-1] + mmtxt + "}"
lines += [r"\bottomrule", r"\end{tabular}%", "}", r"\end{table}", ""]
open(os.path.join(TAB, "tab_convergence.tex"), "w").write("\n".join(lines))

# ---------------------------------------------------------------- forecast table
by = {r["benchmark"]: r for r in conv}
des = {(r["role"], r["design"], r["careers_to"]): r for r in read("implied_alpha_designs.csv")}


def cell(name):
    r = by.get(name)
    if r is None:
        return "---"
    star = "" if r["alpha0.2_in_interval"] == "1" else "$^{\\dagger}$"
    return f"{fa(r['argmax_alpha'])} {interval(r['boot_lo'], r['boot_hi'])}{star}"


rows = []
for role, rl in (("Hitters", "H"), ("Pitchers", "P")):
    aw = "MVP" if rl == "H" else "MVP+CY"
    for design, lab, cut in (("checkpoint k=3", "3 seasons", "2023"), ("checkpoint k=5", "5 seasons", "2023"),
                             ("midpoint", "midpoint", "2016")):
        if design.startswith("checkpoint"):
            war = f"{role}, {design} (careers to 2023): future WAR"
            hof = f"{role}, {design} (careers to 2023): Hall of Fame"
        else:
            war = f"{role}, {design} (careers to 2016): future WAR"
            hof = f"{role}, {design} (careers to 2016): Hall of Fame"
        ast = f"{role}, {design} (careers to 2016): future All-Star selections"
        awd = f"{role}, {design} (careers to 2016): future award shares ({aw})"
        dd = des[(role, design, cut)]
        rows.append(f"{role}, {lab} & {cell(war)} & {cell(ast)} & {cell(awd)} & {cell(hof)} & "
                    f"{float(dd['beta']):.2f} & {float(dd['kappa']):.2f} & {float(dd['rate_spearman']):.2f} \\\\")
    if rl == "H":
        rows.append(r"\midrule")
lines = [r"\begin{table}[htbp]", r"\centering",
         r"\caption{Forecasts from early-career checkpoints (after three or five seasons in the role) and from the first "
         r"half of a career (midpoint split). Entries are the exponent $\hat\alpha$ that maximizes the Spearman "
         r"correlation with the future outcome (AUC for Hall of Fame election), with its 95\% bootstrap interval; "
         r"$^{\dagger}$ marks intervals that exclude $\tfrac15$. Last three columns: exposure persistence $\beta$ "
         r"(slope of $\log N_{\mathrm{future}}$ on $\log N$), rate persistence $\kappa$ (slope of $\log r_{\mathrm{future}}$ "
         r"on $\log r$, players with positive $\WAR$ in both periods) and the Spearman correlation $\rho_r$ between early "
         r"and future rates. If future rate and exposure were independent, Proposition~\ref{prop:target} would put the "
         r"optimum for a cumulative target at $\alpha = 0$ whenever $\beta \ge \kappa$; this matches the pitcher and "
         r"midpoint designs but not the hitter checkpoints (Section~\ref{sec:forecast}). Future $\WAR$ at checkpoints uses careers ending by 2023; midpoint future $\WAR$ and all honor outcomes use careers ending by 2016 "
         r"(Hall of Fame: by 2010).}",
         r"\label{tab:forecast}", r"\footnotesize", r"\resizebox{\textwidth}{!}{%",
         r"\begin{tabular}{@{}lccccccc@{}}", r"\toprule",
         r" & \multicolumn{4}{c}{\textbf{$\hat\alpha$ [95\% interval] for the future outcome}} & \multicolumn{3}{c}{\textbf{Persistence}} \\",
         r"\cmidrule(lr){2-5} \cmidrule(l){6-8}",
         r"\textbf{Design} & $\WAR$ & All-Star selections & Award shares & Hall of Fame & $\beta$ & $\kappa$ & $\rho_r$ \\",
         r"\midrule"] + rows + [r"\bottomrule", r"\end{tabular}%", "}", r"\end{table}", ""]
open(os.path.join(TAB, "tab_forecast.tex"), "w").write("\n".join(lines))

# ---------------------------------------------------------------- expert table
ex = {(r["list"], r["metric"]): r for r in read("expert_rankings.csv")}
summ11 = open(os.path.join(OUT, "expert_summary.txt")).read()
best = re.findall(r"best alpha: Spearman ([\d.]+) \(([\d.]+)\); AUC ([\d.]+) \(([\d.]+)\)", summ11)
cols = ["WAR", "JAWS", "Z0.20", "Z0.25", "Z0.50", "Z1.00", "Z0.50_c1.2", "Z0.50_c59/41"]
body = []
for (lst, lab, n), b in zip((("tsn1998", "Sporting News 1998", "1{,}592"), ("espn2022", "ESPN 2022", "2{,}082")), best):
    r1 = " & ".join(f"{float(ex[(lst, c)]['spearman_list_order']):.3f} / {float(ex[(lst, c)]['membership_auc']):.3f}"
                    for c in cols)
    r2 = " & ".join(ex[(lst, c)]["pitchers_in_top100"] for c in cols)
    body.append(f"{lab} & $\\rho$ / AUC & {r1} & {float(b[0]):.2f} / {float(b[2]):.2f} \\\\")
    body.append(f"($n = {n}$) & pitchers & {r2} & \\\\")
    body.append(r"\midrule")
body = body[:-1]
lines = [r"\begin{table}[htbp]", r"\centering",
         r"\caption{Agreement with expert top-100 lists, careers through the season before publication. Entries are the "
         r"Spearman correlation with list order among the $100$ listed players / the AUC for list membership in the "
         r"universe; the second row of each list gives the number of pitchers in the metric's top $100$ (lists: $28$ and "
         r"$27$). Two-way records are combined by Definition~\ref{def:twoway} (using its $\alpha \to 1^-$ limit at $Z_1$); "
         r"$c$ multiplies pitcher scores. The final "
         r"column gives the in-sample optimal exponents $\hat\alpha_\rho$ / $\hat\alpha_{\mathrm{AUC}}$ on a $0.05$ grid "
         r"(achieving $\rho = %s$, $\mathrm{AUC} = %s$ on Sporting News 1998 and $\rho = %s$, $\mathrm{AUC} = %s$ on "
         r"ESPN 2022).}" % (best[0][1], best[0][3], best[1][1], best[1][3]),
         r"\label{tab:expert}", r"\footnotesize", r"\setlength{\tabcolsep}{4pt}", r"\resizebox{\textwidth}{!}{%",
         r"\begin{tabular}{@{}llccccccccc@{}}", r"\toprule",
         r" & & & & & & & & $Z_{1/2}$ & $Z_{1/2}$ & $\hat\alpha$ \\",
         r"\textbf{List} & & $\WAR$ & $\JAWS$ & $Z_{1/5}$ & $Z_{1/4}$ & $Z_{1/2}$ & $Z_1$ & ($c = 1.2$) & "
         r"($c = 59/41$) & ($\rho$ / AUC) \\", r"\midrule"] + body + [r"\bottomrule", r"\end{tabular}%", "}",
                                                                      r"\end{table}", ""]
open(os.path.join(TAB, "tab_expert.tex"), "w").write("\n".join(lines))

# ---------------------------------------------------------------- appendix: all benchmarks
def short(name):
    s = name
    s = s.replace("Hall of Fame AUC: ", "HOF: ").replace("Expert list TSN 1998", "Sporting News 1998").replace("Expert list ", "")
    s = s.replace(" (careers to 2023)", "").replace(" (careers to 2016)", "")
    s = s.replace("checkpoint k=", "checkpoint ").replace("Hitters (8 positions pooled)", "Hitters")
    s = s.replace(": Spearman with list order", ", list order").replace(": membership AUC (universe 1592)", ", membership")
    s = s.replace(": membership AUC (universe 2082)", ", membership")
    s = s.replace("future award shares (MVP+CY)", "future MVP+CY shares").replace("future award shares (MVP)",
                                                                                 "future MVP shares")
    s = s.replace("career award shares (MVP+CY)", "MVP+CY shares").replace("career award shares (MVP)", "MVP shares")
    s = s.replace("career All-Star selections", "All-Star selections").replace(", concurrent", "")
    s = s.replace("future All-Star selections", "future All-Star")
    s = s.replace("future WAR", "future $\\WAR$")
    return s.replace("+", "\\,+\\,") if "HOF:" in s else s


sections = [("judgment", "Judgments of finished careers"), ("concurrent", "Concurrent season honors"),
            ("forecast", "Forecasts"), ("talent-contrast", "Contrast: future per-event rate (not a career-value target)")]
body = []
for cat, title in sections:
    rs = [r for r in conv if r["category"] == cat and (r["in_headline"] == "1" or cat == "talent-contrast")]
    if cat == "talent-contrast":
        rs = [r for r in rs if "2023" in r["benchmark"] or "midpoint" in r["benchmark"]]
    body.append(r"\multicolumn{8}{@{}l}{\emph{%s}} \\" % title)
    for r in rs:
        body.append(f"{short(r['benchmark'])} & {int(float(r['n'])):,} & {f3(r['m(0)'])} & {f3(r['m(0.2)'])} & "
                    f"{f3(r['m(0.5)'])} & {f3(r['m(1)'])} & {fa(r['argmax_alpha'])} "
                    f"{interval(r['boot_lo'], r['boot_hi'])} & {ireg(r)} \\\\")
    body.append(r"\midrule")
body = body[:-1]
lines = [r"\section{Every benchmark}", r"\label{app:benchmarks}", "",
         r"Table~\ref{tab:benchmarks} lists every benchmark of Section~\ref{sec:convergence}: its metric (AUC for "
         r"Hall of Fame election and list membership, Spearman correlation otherwise) at $\alpha = 0$, $\tfrac15$, "
         r"$\tfrac12$ and $1$, the maximizing exponent $\hat\alpha$ with its 95\% bootstrap interval, and the "
         r"regression-implied exponent $\alpha_{\mathrm{reg}} = -c_N/c_W$ from a regression of the target on $\log W$ and "
         r"$\log N$ (players with $W > 0$, using combined career $\WAR = \WAR_{\mathrm{pos}} + \WAR_{\mathrm{pitch}}$ and "
         r"combined exposure $\PA + \BF$ for the two expert lists; 95\% bootstrap interval shown unless it is wider than $4$; values below $-2$ "
         r"are shown as $<-2$). A negative $\alpha_{\mathrm{reg}}$ means that, in the log-linear fit, the target rewards "
         r"exposure even more than career $\WAR$ does; for most such benchmarks the best member of the family is "
         r"$\alpha = 0$, but not for hitters' checkpoint forecasts of future $\WAR$ and MVP shares, where the rank-based "
         r"optimum is interior (the fit excludes players with $W \le 0$, who matter for the Spearman criterion). "
         r"Pitcher forecasts have very negative values because, once $\log N$ is known, early $\WAR$ adds little. "
         r"Across the $42$ benchmarks the Spearman correlation between $\hat\alpha$ and $\alpha_{\mathrm{reg}}$ is "
         r"$0.79$. The last block shows that future per-event rates, a talent target, call for large exponents at "
         r"checkpoints ($0.95$--$1$) but not in the pitcher midpoint design ($0.20$).",
         "", r"\begin{table}[htbp]", r"\centering",
         r"\caption{Every benchmark. $m(\alpha)$ is the benchmark's metric at exponent $\alpha$.}",
         r"\label{tab:benchmarks}", r"\scriptsize", r"\setlength{\tabcolsep}{3.5pt}",
         r"\begin{tabular}{@{}lrcccccc@{}}", r"\toprule",
         r"\textbf{Benchmark} & $n$ & $m(0)$ & $m(\tfrac15)$ & $m(\tfrac12)$ & $m(1)$ & $\hat\alpha$ [95\%] & "
         r"$\alpha_{\mathrm{reg}}$ [95\%] \\", r"\midrule"] + body + [r"\bottomrule", r"\end{tabular}", r"\end{table}", ""]
open(os.path.join(TAB, "app_benchmarks.tex"), "w").write("\n".join(lines))
print("wrote tab_convergence.tex, tab_forecast.tex, tab_expert.tex, app_benchmarks.tex to", TAB)

# Figure 1 is drawn by 16_alpha_convergence.py; copy it next to the paper if changed.
import shutil  # noqa: E402
FIG_SRC = os.path.join(OUT, "figures", "fig_alpha_curves.pdf")
FIG_DST = os.path.join(os.path.dirname(os.path.dirname(OUT)), "figures")
FIG_DST_FILE = os.path.join(FIG_DST, "fig_alpha_curves.pdf")
if os.path.exists(FIG_SRC):
    os.makedirs(FIG_DST, exist_ok=True)
    same = (os.path.exists(FIG_DST_FILE)
            and open(FIG_SRC, "rb").read() == open(FIG_DST_FILE, "rb").read())
    if not same:
        shutil.copy2(FIG_SRC, FIG_DST_FILE)
        print("copied Figure 1 to", FIG_DST)
    else:
        print("Figure 1 unchanged in", FIG_DST)


def _check_paper_tables_sync():
    """Verify all generated .tex tables and all 5 manuscript-only tables match zwar_paper.tex."""
    paper_lines = open(os.path.join(os.path.dirname(ROOT), "zwar_paper.tex"), encoding="utf-8").read().splitlines()
    paper_tex = "\n".join(paper_lines) + "\n"

    # 1) Generated .tex tables (Tables 3, 5, 6, 7-11, 13)
    tex_files = sorted(f for f in os.listdir(TAB) if f.endswith(".tex"))
    for fname in tex_files:
        body = open(os.path.join(TAB, fname), encoding="utf-8").read()
        assert body in paper_tex, f"{fname} out of sync with zwar_paper.tex"

    def table_rows(label):
        i = next(idx for idx, line in enumerate(paper_lines) if f"\\label{{{label}}}" in line)
        s = next(idx for idx in range(i, len(paper_lines)) if r"\midrule" in paper_lines[idx]) + 1
        e = next(idx for idx in range(s, len(paper_lines)) if r"\bottomrule" in paper_lines[idx])
        rows = []
        for idx in range(s, e):
            line = paper_lines[idx].strip()
            if not line or line == r"\midrule" or r"\multicolumn" in line or not line.endswith(r"\\"):
                continue
            rows.append([c.strip() for c in line[:-2].split("&")])
        return rows

    # 2) Table 2 (tab:gamma) vs season_value_summary.txt
    sv_txt = open(os.path.join(OUT, "season_value_summary.txt"), encoding="utf-8").read()
    gam_rows = table_rows("tab:gamma")
    assert len(gam_rows) == 3
    for row, key in zip(gam_rows, ("berth", "pennant", "ws")):
        m_lin = re.search(
            rf"== {key}\n.*?"
            rf"context-neutral gamma: slope ([\d.]+) (\[[\d., ]+\]) \(alpha ([\d.]+)\).*?\n"
            rf"  actual-context gamma:\s+slope ([\d.]+) (\[[\d., ]+\]) \(alpha ([\d.]+)\)",
            sv_txt, re.S)
        m_qd = re.search(
            rf"== {key} \(quadratic logit\)\n.*?"
            rf"context-neutral gamma: slope ([\d.]+) \(alpha [\d.]+\).*?\n"
            rf"  actual-context gamma:\s+slope ([\d.]+) ",
            sv_txt, re.S)
        gn, nci, an, ga, aci, aa = m_lin.groups()
        qn, qa = m_qd.groups()
        exp = [row[0], f"{float(gn):.2f} {nci}", f"{float(an):.2f}",
               f"{float(ga):.2f} {aci}", f"{float(aa):.2f}", f"{float(qn):.2f} / {float(qa):.2f}"]
        assert row == exp, f"tab:gamma {key} mismatch: {row} != {exp}"

    # 3) Table 4 (tab:hof) vs hof_auc.csv, hof_cv_alpha.csv, hof_summary.txt, alpha_convergence.csv
    hof_auc = {r["pool"]: r for r in read("hof_auc.csv")}
    hof_cv = {r["pool"]: r for r in read("hof_cv_alpha.csv")}
    hof_txt = open(os.path.join(OUT, "hof_summary.txt"), encoding="utf-8").read()
    ac_by = {r["benchmark"]: r for r in conv}
    war7_3dp = {}
    for line in hof_txt.splitlines():
        m = re.match(r"^(\S.+?)\s{2,}(\d+)\s+(\d+)\s+0\.\d+\s+(0\.\d+)\s+", line)
        if m:
            war7_3dp[m.group(1).strip()] = m.group(4)
    cv_3dp = dict(re.findall(r"^\s+(.+?)\s{2,}held-out AUC: CV-alpha (0\.\d+)", hof_txt, re.M))
    pool_map = [
        ("Hitters (8 positions pooled)", "Hitters (8 positions pooled)"),
        ("Starting pitchers", "Starting pitchers"),
        ("Relief pitchers", "Relief pitchers"),
        ("Hitters + SP pooled", "Hitters + SP pooled"),
        ("SP + RP pooled", "SP + RP pooled"),
        ("Contested hitters", "Contested hitters"),
        ("Contested SP", "Contested SP"),
        ("Contested hitters + SP", "Contested hitters + SP"),
    ]
    hof_rows = table_rows("tab:hof")
    assert len(hof_rows) == 8
    for row, (tex_name, csv_name) in zip(hof_rows, pool_map):
        hr = hof_auc[csv_name]
        assert f3(hr["WAR7"]) == war7_3dp[csv_name], f"{csv_name}: CSV WAR7 {hr['WAR7']} != {war7_3dp[csv_name]}"
        assert f3(hof_cv[csv_name]["cv_alpha_auc"]) == cv_3dp[csv_name], (
            f"{csv_name}: CSV CV {hof_cv[csv_name]['cv_alpha_auc']} != {cv_3dp[csv_name]}")
        ac = ac_by[f"Hall of Fame AUC: {csv_name}"]
        z02, z05 = float(hr["Z_alpha0.2"]), float(hr["ZWAR"])
        z02_s, z05_s = f3(z02), f3(z05)
        jaws_s = f3(hr["JAWS"])
        if hr["S/R_JAWS"] and csv_name not in ("Hitters (8 positions pooled)", "Contested hitters"):
            jaws_s += f" ({f3(hr['S/R_JAWS'])})"
        exp = [
            tex_name, f"{int(hr['n']):,}", hr["hof"], f3(hr["WAR"]), war7_3dp[csv_name], jaws_s,
            f3(hr["WAA"]), f3(hr["SPW"]),
            f"\\textbf{{{z02_s}}}" if z02 >= z05 else z02_s,
            f"\\textbf{{{z05_s}}}" if z05 > z02 else z05_s,
            f"{fa(hr['best_alpha'])} ({f3(hr['best_alpha_auc'])})",
            interval(ac["boot_lo"], ac["boot_hi"]), cv_3dp[csv_name],
        ]
        assert row == exp, f"tab:hof {tex_name} mismatch: {row} != {exp}"

    # 4) Table 12 (tab:alpha) vs alpha_ranks.csv
    ar_rows = {(r["pool"], r["player"]): r for r in read("alpha_ranks.csv")}
    a_cols = ["0.0", "0.2", "0.25", "0.3", "0.4", "0.5", "0.6", "0.7", "1.0"]
    name_map = {r"Pedro Mart\'{i}nez": "Pedro Martinez", "Hank Aaron": "Henry Aaron"}
    alpha_rows = table_rows("tab:alpha")
    assert len(alpha_rows) == len(ar_rows) == 19
    for idx_r, row in enumerate(alpha_rows):
        pool_k = "hitters" if idx_r < 9 else "pitchers"
        ar = ar_rows[(pool_k, name_map.get(row[0], row[0]))]
        exp = [row[0]] + [(f"\\textbf{{{ar['ours_' + c]}}}" if c in ("0.2", "0.5") else ar["ours_" + c]) for c in a_cols]
        assert row == exp, f"tab:alpha {pool_k} {row[0]} mismatch: {row} != {exp}"

    # 5) Table 14 (tab:null) vs null_baseline_summary.txt
    nb_txt = open(os.path.join(OUT, "null_baseline_summary.txt"), encoding="utf-8").read()
    nb_diffs = {m.group(1).strip(): m.group(2)
                for m in re.finditer(r"^\s+(.+?)\s{2,}AUC\(WAA/sqrtN\)=[\d.]+: minus Z_1/2 (\[[-+\d., ]+\])", nb_txt, re.M)}
    null_rows = table_rows("tab:null")
    assert len(null_rows) == 8
    for row, (tex_name, csv_name) in zip(null_rows, pool_map):
        blk_m = re.search(rf"^\s*{re.escape(csv_name)}\s+overall best.*?\n(.*?)(?=\n\s*\S|\n\n)", nb_txt, re.M | re.S)
        blk = blk_m.group(1)
        lam = {float(m.group(1)): (m.group(2), m.group(3), m.group(4))
               for m in re.finditer(r"l=([\d.]+): a\*=([\d.]+) \(([\d.]+)\), a=\.5 ([\d.]+)", blk)}
        exp = [tex_name, lam[0.0][2], lam[0.5][2], lam[1.0][2], lam[2.0][2],
               f"{lam[0.0][0]} ({lam[0.0][1]})", f"{lam[0.5][0]} ({lam[0.5][1]})", f"{lam[1.0][0]} ({lam[1.0][1]})",
               f"${nb_diffs[csv_name]}$" if csv_name in nb_diffs else "---"]
        assert row == exp, f"tab:null {tex_name} mismatch: {row} != {exp}"

    # 6) Table 15 (tab:seasons) vs season_unit_summary.txt
    su_txt = open(os.path.join(OUT, "season_unit_summary.txt"), encoding="utf-8").read()
    seas_rows = table_rows("tab:seasons")
    assert len(seas_rows) == 8
    for row, (tex_name, csv_name) in zip(seas_rows, pool_map):
        m = re.search(
            rf"^{re.escape(csv_name)}\s+(0\.\d+)\s+(0\.\d+)\s+(0\.\d+)\s+"
            rf"([\d.]+ \(0\.\d+\))\s+([\d.]+ \(0\.\d+\))\s+[\d.]+ \(0\.\d+\)\s+(\[[-+\d., ]+\])",
            su_txt, re.M)
        ev02, se02, s100, bev, bse, ci = m.groups()
        exp = [tex_name, ev02, se02, s100, bev, bse, f"${ci}$"]
        assert row == exp, f"tab:seasons {tex_name} mismatch: {row} != {exp}"

    print(f"Verified {len(tex_files)}/{len(tex_files)} generated .tex tables and all 5 manuscript-only "
          f"tables (tab:gamma, tab:hof, tab:alpha, tab:null, tab:seasons) against zwar_paper.tex")


_check_paper_tables_sync()
