/* 官方客流对标模块（所有城市页共用，需在 sim-core-*.js 之后加载）
   作用：
   1) 把早高峰单峰曲线换成“早高峰 + 晚高峰”的全日双峰曲线；
   2) 用官方日均客运量反标定需求系数 K.DEMAND，使模拟客流与官方同量级；
   3) 报告里的客运量按 1/SAMPLE 还原成真实人数；
   4) 页面右下角显示“官方 vs 模拟”偏差。 */
(function () {
  if (window.__OFFICIAL_CALIB__) return;
  window.__OFFICIAL_CALIB__ = true;

  var SRC = window.CITY_DAILY_SRC || '';
  var TABLE = window.CITY_DAILY || {};
  var EST = window.CITY_DAILY_EST || [];
  var cityName = (function () {
    var t = (document.title || '').split('·')[0].replace(/地铁|线网|模拟器|总图|\s/g, '');
    return t === '杭绍甬' ? '杭绍甬三城' : t;
  })();
  var official = TABLE[cityName] || 0;
  var isEst = EST.indexOf(cityName) >= 0;
  var calib = null;
  var lastSig = '';

  /* ---------- 全日双峰曲线 ---------- */
  if (typeof peakFactor === 'function') {
    peakFactor = function (t) {
      var h = t / 60;
      var am = 1.30 * Math.exp(-Math.pow((h - 8.0) / 0.72, 2));
      var pm = 1.02 * Math.exp(-Math.pow((h - 18.1) / 0.85, 2));
      return 0.42 + am + pm;
    };
  }

  function integrate(a, b) {
    var s = 0;
    for (var t = a; t < b; t += 1) s += peakFactor(t);
    return s;
  }

  /* ---------- 标定：让全日乘次 ≈ 官方日均 ---------- */
  function calibrate() {
    if (!official) return null;
    if (typeof App === 'undefined' || !App || !App.lines) return null;
    if (typeof pickOrigin !== 'function') return null;
    try { if (typeof weightPool === 'function') weightPool(); } catch (e) {}
    if (!App.totalWeight) return null;
    // 线网没变就复用上次标定，避免每次开跑都重新抽样
    var sig = JSON.stringify([App.totalWeight, App.lines.filter(function (line) { return line.enabled; })
      .map(function (line) { return [line.id, lineArms(line).map(function (arm) { return arm.stations; })]; })]);
    if (calib && sig === lastSig) { K.DEMAND = calib.demand; return calib; }
    // 抽样估计人均乘次（含换乘）
    var sum = 0, n = 0, tries = 0;
    while (n < 900 && tries < 2600) {
      tries++;
      var o, d, L;
      try { o = pickOrigin(); d = pickDest(o); L = getLegs(o, d); } catch (e) { break; }
      if (L && L.legs && L.legs.length) { sum += L.legs.length; n++; }
    }
    var legs = n ? sum / n : 1.45;
    var day = integrate(330, 1410);           // 05:30 - 23:30
    var total = official * 1e4;               // 乘次 / 日（真实人数）
    var inv = 1 / (K.SAMPLE || 0.01);          // 抽样比：1 名样本乘客 = inv 名真实乘客
    // spawnDemand 生成的是“样本乘客”，所以目标要按抽样比缩小
    var k = total / (inv * App.totalWeight * day * legs);
    if (!isFinite(k) || k <= 0) return null;
    K.DEMAND = k;
    calib = { legs: legs, day: day, target: total, demand: k };
    lastSig = sig;
    return calib;
  }

  /* ---------- 包装 startSim：先标定，再按运行时段设置起始时间 ---------- */
  if (typeof startSim === 'function') {
    var _start = startSim;
    startSim = function (opts) {
      opts = opts || {};
      calibrate();
      var dur = opts.duration || 2;
      K.SIM_START = dur >= 12 ? 330 : 420;
      return _start(opts);
    };
  }

  /* ---------- 包装 finishSim：还原真实量级 + 官方对比 ---------- */
  if (typeof finishSim === 'function') {
    var _finish = finishSim;
    finishSim = function (sim) {
      sim = sim || App.sim;
      var r = _finish(sim);
      try {
        if (!r) return r;
        var scale = 1 / (K.SAMPLE || 0.01);
        r.gen = Math.round((r.gen || 0) * scale);
        r.done = Math.round((r.done || 0) * scale);
        r.lost = Math.round((r.lost || 0) * scale);
        var rides = 0;
        (r.lines || []).forEach(function (l) {
          l.boardings = Math.round((l.boardings || 0) * scale);
          rides += l.boardings;
        });
        var a = sim ? sim.t0 : K.SIM_START;
        var b = sim ? Math.min(sim.t, sim.tEnd) : a + 120;
        var day = integrate(330, 1410) || 1;
        var share = integrate(a, b) / day;
        r.rides = rides;
        r.share = share;
        r.dailyEst = share > 0 ? rides / share : rides;
        if (official) {
          r.official = official * 1e4;
          r.dev = (r.dailyEst - r.official) / r.official;
        }
        paint(r);
      } catch (e) {}
      return r;
    };
  }

  /* ---------- 右下角对比读数 ---------- */
  var box = null;
  function ensureBox() {
    if (box && document.body.contains(box)) return box;
    box = document.createElement('div');
    box.id = 'officialCalibBox';
    box.style.cssText = [
      'position:fixed', 'right:14px', 'bottom:14px', 'z-index:9999',
      'background:rgba(9,20,35,.92)', 'border:1px solid #2f5c85', 'border-radius:10px',
      'padding:10px 12px', 'font:12px/1.6 "Microsoft YaHei",sans-serif',
      'color:#cfe6ff', 'box-shadow:0 6px 22px rgba(0,0,0,.35)', 'max-width:290px',
      'backdrop-filter:blur(6px)'
    ].join(';');
    document.body.appendChild(box);
    return box;
  }
  function fmt(v) { return (v / 1e4).toFixed(1); }
  function paint(r) {
    var el = ensureBox();
    if (!official) {
      el.innerHTML = '<b style="color:#8fd0ff">' + cityName + ' · 客流对标</b><br>' +
        '<span style="color:#93a7bd">该版本暂无日均客运量基准</span>';
      return;
    }
    var dev = r.dev;
    var color = Math.abs(dev) <= 0.1 ? '#6ee7b7' : (Math.abs(dev) <= 0.2 ? '#fbbf24' : '#f87171');
    var lostRate = r.gen ? r.lost / r.gen : 0;
    el.innerHTML =
      '<b style="color:#8fd0ff">' + cityName + ' · 客流对标</b><br>' +
      (isEst ? '估算日均 <b>' : '官方日均 <b>') + official.toFixed(1) + '</b> 万乘次' + '<br>' +
      '模拟折算 <b>' + fmt(r.dailyEst) + '</b> 万乘次<br>' +
      '偏差 <b style="color:' + color + '">' + (dev >= 0 ? '+' : '') + (dev * 100).toFixed(1) + '%</b>' +
      (lostRate > 0.03
        ? '<br><span style="color:#fbbf24">未完成出行 ' + (lostRate * 100).toFixed(1) + '%</span>'
        : '') +
      '<div style="color:#7f95ab;margin-top:3px">' + SRC + '</div>';
  }
  function idle() {
    var el = ensureBox();
    el.innerHTML = '<b style="color:#8fd0ff">' + cityName + ' · 客流对标</b><br>' +
      (official
        ? (isEst ? '估算日均 <b>' : '官方日均 <b>') + official.toFixed(1) + '</b> 万乘次' + '<br><span style="color:#93a7bd">开始仿真后显示模拟值与偏差</span>'
        : '<span style="color:#93a7bd">该版本暂无日均客运量基准</span>');
    upgradeUI();
  }

  /* 给仿真面板加“全日 18h”能力 */
  function upgradeUI() {
    var dur = document.getElementById('simDur');
    var start = document.getElementById('btnStartSim');
    if (!dur || !start) return;
    var wrap = start.parentNode;
    if (!wrap || document.getElementById('btnFullDay')) return;
    dur.max = 18;
    var b = document.createElement('button');
    b.id = 'btnFullDay';
    b.className = start.className || 'btn';
    b.textContent = '全日对标 · 18h';
    b.title = '05:30–23:30 全日双高峰，按官方日均客运量对标';
    b.style.marginTop = '8px';
    b.addEventListener('click', function () {
      dur.value = 18;
      dur.dispatchEvent(new Event('input', { bubbles: true }));
      start.click();
    });
    wrap.appendChild(b);
  }
  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', idle);
  } else { idle(); }

  window.OFFICIAL = { city: cityName, daily: official, calibrate: calibrate, get: function () { return calib; } };
})();
