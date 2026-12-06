#!/usr/bin/env python3
"""由 mj-landscape.css 生成 mj-desktop.css（电脑/大屏横屏）和 mj-portrait.css（竖屏）。
手机横屏样式里的 px / rem 全部换成 calc(N * var(--u))，--u = 有效牌桌高度 / 330，
所以同一套构图在大屏上等比放大。改了 mj-landscape.css 的第 3~8 节后，重新运行本脚本即可：
    python3 tools/gen-mj-responsive.py
"""
import re, pathlib
root = pathlib.Path(__file__).resolve().parent.parent
src = (root / "mj-landscape.css").read_text(encoding="utf-8")
a = src.index("  /* ── 3) 牌桌")
b = src.index("  /* ── 6) 弹窗在矮屏上不被裁切")
body = src[a:b]

def px(m):
    v = float(m.group(1))
    if v == 0:
        return "0"
    return "calc(%g * var(--u))" % v
def rem(m):
    return "calc(%g * var(--u))" % round(float(m.group(1)) * 16, 2)
body = re.sub(r"(?<![\w.-])(-?\d*\.?\d+)px", px, body)
body = re.sub(r"(?<![\w.-])(-?\d*\.?\d+)rem", rem, body)
# 电脑版保留原生顶栏（固定 40px），整张牌桌从顶栏下沿开始
head = '''/* mj-desktop.css — 四人麻将「电脑 / 大屏横屏」牌桌（台麻手游式横向宽桌）。
   由 tools/gen-mj-responsive.py 从 mj-landscape.css 自动生成，请勿手改；改 mj-landscape.css 后重新生成。
   与手机横屏同一套构图，尺寸按有效牌桌高度 --H 等比放大（--u = --H / 330）。
   只在 min-height:561px 的横屏窗口生效；手机横屏仍用 mj-landscape.css。 */
@media (orientation: landscape) and (min-height: 561px) {
  :root {
    --TB: 40px;
    /* 有效高度：窗口矮而窄时按宽度折算，避免左右牌河互相叠 */
    --H: min(calc(100dvh - var(--TB)), calc(100vw / 2.1));
    --u: calc(var(--H) / 330);
    --vo: calc((100dvh - var(--TB) - var(--H)) / 2);
    --pw: min(calc(var(--H) * 0.175), calc((100vw - 120 * var(--u)) / 15.4), calc(150 * var(--u)));
    --ph: calc(var(--pw) * 1.38);
    --dw: min(calc(var(--H) * 0.062), calc(100vw * 0.0235));   --dh: calc(var(--dw) * 1.34);  /* 牌河牌宽同时受窗口宽度限制，防止左右牌河与北家牌河相叠 */
    --sw: calc(var(--H) * 0.042);   --sh: calc(var(--sw) * 1.4);
    --mw: calc(var(--H) * 0.046);   --mh: calc(var(--mw) * 1.34);
    --tw: calc(var(--H) * 0.075);   --th: calc(var(--tw) * 1.35);
    --sidebar-w: 0px;
    --tf: calc(var(--dw) * 0.62);   --ptf: calc(var(--pw) * 0.5);
    --tcf: calc(var(--dw) * 0.26);  --tsf: calc(var(--dw) * 0.3);
    --pin-cw: calc(var(--tw) * 0.2);   --pin-ch: calc(var(--tw) * 0.2);   --pin-ds: calc(var(--tw) * 0.15);  --pin-1s: calc(var(--tw) * 0.6);
    --ppin-cw: calc(var(--pw) * 0.25); --ppin-ch: calc(var(--pw) * 0.25); --ppin-ds: calc(var(--pw) * 0.21); --ppin-1s: calc(var(--pw) * 0.71);
    --dpin-cw: calc(var(--dw) * 0.27); --dpin-ch: calc(var(--dw) * 0.27); --dpin-ds: calc(var(--dw) * 0.21); --dpin-1s: calc(var(--dw) * 0.55);
    --bam-w: calc(var(--tw) * 0.1);    --bam-h: calc(var(--tw) * 0.25);   --bam-sw: calc(var(--tw) * 0.15);  --bam-sh: calc(var(--tw) * 0.7);
    --pbam-w: calc(var(--pw) * 0.14);  --pbam-h: calc(var(--pw) * 0.32);  --pbam-sw: calc(var(--pw) * 0.21); --pbam-sh: calc(var(--pw) * 0.78);
    --dbam-w: calc(var(--dw) * 0.13);  --dbam-h: calc(var(--dw) * 0.3);   --dbam-sw: calc(var(--dw) * 0.2); --dbam-sh: calc(var(--dw) * 0.62);
    --bam-wrap-w: calc(var(--tw) * 0.6); --pbam-wrap-w: calc(var(--pw) * 0.78); --dbam-wrap-w: calc(var(--dw) * 0.5);
  }
  body { padding: 0 !important; overflow: hidden; }
  .log-panel-float { display: none !important; }
  #app { padding: 0 !important; }

'''
# 窗口比 2.1:1 更方时，有效高度 --H 小于实际可用高度：中段元素（西/东牌河、信息盘）下移 --vo，使其落在牌桌中部
for sel in (".discard-center .dc-west .discard-row-v", ".discard-center .dc-east .discard-row-v", ".turn-compass, #turn-compass"):
    i = body.index(sel)
    j = body.index("}", i)
    seg = body[i:j]
    seg2 = re.sub(r"top: calc\(var\(--H\) \* ([0-9.]+)\)", r"top: calc(var(--H) * \1 + var(--vo))", seg, count=1)
    assert seg != seg2, sel
    body = body[:i] + seg2 + body[j:]
(root / "mj-desktop.css").write_text(head + body.rstrip() + "\n}\n", encoding="utf-8")
print("wrote mj-desktop.css")

# ───────────── 竖屏：纵向十字牌桌 ─────────────
# 手机竖屏 390 宽为基准（--u = --A / 390）：北家在上、南家在下、西/东在两侧，中间是信息盘
body_p = re.sub(r"top: calc\(var\(--H\) \* ([0-9.]+) \+ var\(--vo\)\)", r"top: calc(var(--H) * \1)", body)
topbar = src[src.index("  /* ── 2) 顶栏压成一行"):src.index("  /* ── 3) 牌桌")]
topbar = topbar.replace("34px", "var(--TB)")
head_p = '''/* mj-portrait.css — 四人麻将「竖屏」牌桌（纵向十字构图）。
   由 tools/gen-mj-responsive.py 从 mj-landscape.css 自动生成（最后一段「竖屏专用」是手写模板），请勿手改。
   尺寸以 390 宽为基准：--u = --A / 390，--A 取 min(屏宽, 可用高度 × 0.54)，矮屏会整体缩小。 */
@media (orientation: portrait) {
  :root {
    --TB: 34px;
    --A: min(100vw, calc((100dvh - var(--TB)) * 0.54));
    --u: calc(var(--A) / 390);
    --H: calc(330 * var(--u));
    --pw: calc((var(--A) - 12 * var(--u)) / 15.4);
    --ph: calc(var(--pw) * 1.38);
    --dw: calc(24 * var(--u));   --dh: calc(var(--dw) * 1.34);
    --sw: calc(14 * var(--u));   --sh: calc(var(--sw) * 1.4);
    --mw: calc(15 * var(--u));   --mh: calc(var(--mw) * 1.34);
    --tw: calc(29 * var(--u));   --th: calc(var(--tw) * 1.35);
    --sidebar-w: 0px;
    --tf: calc(var(--dw) * 0.62);   --ptf: calc(var(--pw) * 0.5);
    --tcf: calc(var(--dw) * 0.26);  --tsf: calc(var(--dw) * 0.3);
    --pin-cw: calc(var(--tw) * 0.2);   --pin-ch: calc(var(--tw) * 0.2);   --pin-ds: calc(var(--tw) * 0.15);  --pin-1s: calc(var(--tw) * 0.6);
    --ppin-cw: calc(var(--pw) * 0.25); --ppin-ch: calc(var(--pw) * 0.25); --ppin-ds: calc(var(--pw) * 0.21); --ppin-1s: calc(var(--pw) * 0.71);
    --dpin-cw: calc(var(--dw) * 0.27); --dpin-ch: calc(var(--dw) * 0.27); --dpin-ds: calc(var(--dw) * 0.21); --dpin-1s: calc(var(--dw) * 0.55);
    --bam-w: calc(var(--tw) * 0.1);    --bam-h: calc(var(--tw) * 0.25);   --bam-sw: calc(var(--tw) * 0.15);  --bam-sh: calc(var(--tw) * 0.7);
    --pbam-w: calc(var(--pw) * 0.14);  --pbam-h: calc(var(--pw) * 0.32);  --pbam-sw: calc(var(--pw) * 0.21); --pbam-sh: calc(var(--pw) * 0.78);
    --dbam-w: calc(var(--dw) * 0.13);  --dbam-h: calc(var(--dw) * 0.3);   --dbam-sw: calc(var(--dw) * 0.2); --dbam-sh: calc(var(--dw) * 0.62);
    --bam-wrap-w: calc(var(--tw) * 0.6); --pbam-wrap-w: calc(var(--pw) * 0.78); --dbam-wrap-w: calc(var(--dw) * 0.5);
  }
  body { padding: 0 !important; overflow: hidden; }
  #app { padding: 0 !important; }
'''
def U(n): return "calc(%g * var(--u))" % n
CELL = "(var(--dw) + var(--u))"
over = f'''
  .top-bar-center, .bgm-volume {{ display: none !important; }}
  .mj-credit {{ bottom: 2px !important; }}
  /* ═══ 竖屏专用：覆盖上面横屏版的位置（同选择器、更靠后） ═══ */
  /* 牌河：每家 6 列 × 4 排 = 24 张；北在上，南在下，西/东在中段两侧，信息盘居中 */
  .discard-center .discard-row {{ width: calc(6 * {CELL}) !important; height: calc(4 * (var(--dh) + var(--u))) !important; }}
  .discard-center .dc-north .discard-row-h {{ top: calc(50% - {U(250)}); left: calc(50% - 3 * {CELL}); right: auto; bottom: auto; }}
  .discard-center .south-discard-row {{ top: calc(50% + {U(112)}); left: {U(56)}; right: auto; bottom: auto; }}
  .discard-center .dc-west .discard-row-v {{ top: calc(50% - {U(99)}); left: {U(56)}; right: auto; bottom: auto; width: calc(4 * {CELL}) !important; height: calc(6 * (var(--dh) + var(--u))) !important; }}
  .discard-center .dc-east .discard-row-v {{ top: calc(50% - {U(99)}); right: {U(56)}; left: auto; bottom: auto; width: calc(4 * {CELL}) !important; height: calc(6 * (var(--dh) + var(--u))) !important; }}
  .turn-compass, #turn-compass {{ left: calc(50% - {U(38)}); top: calc(50% - {U(38)}); width: {U(76)} !important; height: {U(76)} !important; }}
  .tc-wall-count {{ font-size: {U(26)} !important; }}
  .tc-wall-label {{ font-size: {U(9)} !important; }}
  /* 头像卡：北在左上，西/东在各自牌河的上方外侧，南在手牌上方左侧 */
  .dc-cell > .seat-label.lbl-north {{ left: {U(8)} !important; right: auto !important; top: {U(6)} !important; bottom: auto !important; }}
  .dc-cell > .seat-label.lbl-west  {{ left: {U(8)} !important; right: auto !important; top: calc(50% - {U(190)}) !important; bottom: auto !important; }}
  .dc-cell > .seat-label.lbl-east  {{ right: {U(8)} !important; left: auto !important; top: calc(50% - {U(190)}) !important; bottom: auto !important; }}
  .dc-cell > .seat-label.lbl-south {{ left: {U(8)} !important; right: auto !important; bottom: calc(var(--ph) + {U(14)}) !important; top: auto !important; }}
  :is(.dc-cell, .seat) > .seat-label .game-avatar {{ width: {U(44)} !important; height: {U(44)} !important; font-size: {U(28)} !important; }}
  /* AI 座位：北家条在左上头像右侧；西/东条贴两侧边，副露/花牌排在条的下方 */
  .seat-north {{ left: {U(76)}; top: {U(8)}; }}
  .seat-north .ai-hand-flower-row {{ flex-direction: row !important; }}
  .seat-west  {{ left: {U(8)}; top: calc(50% - {U(118)}); }}
  .seat-east  {{ right: {U(8)}; top: calc(50% - {U(118)}); }}
  .seat-west .ai-hand-flower-row, .seat-east .ai-hand-flower-row {{ flex-direction: column !important; gap: {U(4)} !important; }}
  .seat-west .ai-hand-melds-col, .seat-east .ai-hand-melds-col {{ flex-direction: column !important; }}
  .seat-east, .seat-east .ai-hand-flower-row, .seat-east .ai-hand-melds-col, .seat-east .flowers-row, .seat-east .melds-row {{ align-items: flex-end !important; justify-content: flex-end !important; }}
  .seat-west .melds-row .tile, .seat-east .melds-row .tile, .seat-north .melds-row .tile {{ width: var(--sw) !important; height: var(--sh) !important; }}
  .seat .flowers, .seat .flowers-col {{ max-width: calc(8 * (var(--sw) + var(--u))); }}
  /* 玩家：手牌铺满底部一行，操作按钮在手牌右上，花牌在头像右侧 */
  .seat-south {{ bottom: {U(14)}; }}
  .seat-south .action-bar {{ right: {U(8)} !important; bottom: calc(var(--ph) + {U(14)}) !important; max-width: {U(240)}; }}
  .seat-south .flowers-row-above {{ left: {U(60)}; bottom: calc(var(--ph) + {U(14)}); width: calc(6 * (var(--sw) + var(--u))); }}
  .seat-south .action-bar .btn-action {{ min-width: {U(44)} !important; padding: 0 {U(12)} !important; height: {U(36)} !important; font-size: {U(15)} !important; }}
  .tile.player.drawn-tile {{ margin-left: calc(var(--pw) * 0.25) !important; }}
'''
(root / "mj-portrait.css").write_text(head_p + topbar + body_p.rstrip() + "\n" + over + "}\n", encoding="utf-8")
print("wrote mj-portrait.css")
