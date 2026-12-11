// ==UserScript==
// @name         BiliveEx
// @namespace    https://bilive-helper.userscript
// @version      1.0.2
// @description  BiliveEx  播放控制：自动网页全屏（进房一次）、自动最高画质。弹幕增强：播放器飞行弹幕悬停菜单（暂停 + 复制 / +1，支持 @回复）、聊天区列表 +1 / 复制按钮、发送回流校验与失败划线/半透明提示卡（支持翻页、填回输入框、调透明度与停留时长）、屏蔽官方输入框 .lr-toast 提示、超长弹幕解除字数限制与多色分段串行发送（失败弹出手动编辑确认框）、sb6657 烂梗浮卡（随机/搜索）。屏蔽管理：本地关键词屏蔽。记录历史：按房间持久化发送记录与 Super Chat（SC）历史（顶部弹窗 + 独立标签页）。界面交互：Shadow DOM 隔离样式，支持侧边栏停靠按钮、可拖动贴边悬浮球与双栏可拖动设置窗（Esc 关闭浮层）。
// @author       Or9eek
// @match        https://live.bilibili.com/*
// @run-at       document-start
// @grant        GM_getValue
// @grant        GM_setValue
// @grant        GM_addStyle
// @grant        GM_xmlhttpRequest
// @grant        unsafeWindow
// @connect      api.live.bilibili.com
// @connect      api.bilibili.com
// @connect      api.hguofichp.cn
// @updateURL    https://github.com/Or9eek/BiliveEx/raw/refs/heads/main/BiliveEx.user.js
// @downloadURL  https://github.com/Or9eek/BiliveEx/raw/refs/heads/main/BiliveEx.user.js
// ==/UserScript==

(function () {
  'use strict';

  if (window.__BLEX_INSTALLED__) return;
  window.__BLEX_INSTALLED__ = true;

  const SCRIPT_NAME = 'BiliLiveHelper';
  const SCRIPT_VERSION = '1.0.2';
  const CONFIG_KEY = 'blh_cfg';
  const SEND_LOG_KEY_PREFIX = 'blh_sendlog_';
  const SC_LOG_KEY_PREFIX = 'blh_sclog_';
  const ROOM_ALIAS_KEY = 'blh_room_alias';
  const SB6657_API_RAND_URL = 'https://api.hguofichp.cn/machine/getRandOne';
  const SB6657_API_SEARCH_URL = 'https://api.hguofichp.cn/machine/pageSearch';
  const SB6657_PLUGIN_HEADER_KEY = 'dpahjdoiaw';
  const SB6657_PLUGIN_HEADER_VAL = 'douyinpp';
  const SB6657_SEARCH_PAGE_SIZE = 50;
  const SB6657_REQUEST_TIMEOUT_MS = 12000;
  const DEFAULT_SEND_LOG_LIMIT = 200;
  const MIN_SEND_LOG_LIMIT = 10;
  const MAX_SEND_LOG_LIMIT = 1000;
  const DEFAULT_SC_LOG_LIMIT = 1000;
  const MIN_SC_LOG_LIMIT = 50;
  const MAX_SC_LOG_LIMIT = 5000;
  const DEFAULT_SPLIT_INTERVAL_SEC = 1.5;
  const DEFAULT_TOAST_OPACITY = 50;
  const DEFAULT_ROOM_DANMU_UNIT_LIMIT = 40;

  const SEND_MIN_INTERVAL_MS = 3000;
  const SEND_VERIFY_DELAY_MS = 4000;   // 发送后多久去服务端记录核对
  const DEFAULT_SEND_FAIL_TOAST_SECONDS = 20;
  const DEFAULT_EMOTE_FAIL_TOAST_SECONDS = 5;
  const SELF_BORDER_COLOR = 6750207;   // 0x66ffff，B 站原生自己发送弹幕的蓝色边框颜色
  const SENT_RND_TTL_MS = 30000;
  const QUALITY_RETRY_DELAYS = [3500, 8000, 15000, 26000, 42000, 65000];
  const WEB_MODE_ENTRY_DELAYS = [500, 1500, 2500, 3500];

  const defaultConfig = {
    autoWebFullscreen: false,
    autoHighestQuality: true,

    playerDanmakuMenuEnabled: true,
    plusOneButtonsEnabled: true,
    copyButtonsEnabled: true,
    sendConfirmEnabled: true,
    longDanmakuSplitEnabled: true,
    splitSendIntervalSeconds: DEFAULT_SPLIT_INTERVAL_SEC,
    blockOfficialChatToast: true,
    toastOpacity: DEFAULT_TOAST_OPACITY,
    sendFailToastSeconds: DEFAULT_SEND_FAIL_TOAST_SECONDS,
    emoteFailToastSeconds: DEFAULT_EMOTE_FAIL_TOAST_SECONDS,
    sendLogMaxItems: DEFAULT_SEND_LOG_LIMIT,
    scLogMaxItems: DEFAULT_SC_LOG_LIMIT,

    hideKeywordEnabled: false,
    hideKeywordText: '',

    showPanelButton: true,
    fabSide: 'right',
    fabYRatio: 0.78,
    panelXRatio: null,
    panelYRatio: null,
    activeTab: 'play'
  };

  const runtime = {
    config: loadConfig(),
    bootAt: Date.now(),
    roomId: '', roomIdVerified: false, myUid: '', csrf: '',
    sendQueue: [], sending: false, lastSendAt: 0, lastSendRnd: 0, pendingConfirms: [],
    sendLog: [], sendLogSeq: 0, sendLogLastId: 0, sendLogRoomId: '', logFilter: 'all',
    scLog: [], scLogRoomId: '', scSearchQuery: '', scInitialFetchedRoom: '',
    scStoreSubscribed: new WeakSet(),
    scPopoverState: { host: null, btn: null, cleanup: null, open: false, query: '', clearArmedUntil: 0, clearArmTimer: 0 },
    scPanelClearArmedUntil: 0, scPanelClearArmTimer: 0,
    qualityTimers: [], webModeTimer: 0, webModeToken: 0, webModeHandled: false, webModeObservedBodies: new WeakSet(),
    panelRoot: null, panelShadow: null, sidebarDockBtn: null, statusTimer: 0,
    myName: '',
    selfBorderHooked: false,
    patchedPlayer: null, chatObserver: null,
    lastQuality: '', lastWebMode: null,
    lastFocusedInput: null, toastAnchorCache: null, toastPositionCleanup: null,
    toastPreviewEl: null, toastPreviewRelease: null, toastPreviewHideTimer: 0,
    roomDanmuUnitLimit: 0, roomDanmuLimitRoomId: '',
    batchQueue: [], batchRunning: false, batchJobSeq: 0, batchCancelled: false, batchLastSentAt: 0,
    batchConfirmWaiter: null, batchProgressEl: null, batchPopconfirmEl: null,
    inputEnhancers: new WeakMap(), inputWatcherTimer: 0,
    uidNameCache: new Map(),
    memePickerState: {
      host: null,
      btn: null,
      panel: null,
      vm: null,
      cleanup: null,
      open: false,
      mode: 'confirm',
      fromSearch: false,
      currentIsRandom: false,
      fetchSeq: 0,
      currentMeme: null,
      searchQuery: '',
      searchResults: [],
      searchKeys: new Set(),
      searchPage: 1,
      searchTotal: 0,
      searchHasMore: false,
      searchLoading: false,
      searchError: '',
      randLoading: false,
      randError: ''
    },
    failToastState: {
      items: [],
      index: 0,
      seq: 0,
      cardEl: null,
      timer: 0,
      totalMs: 0,
      remainingMs: 0,
      timerStartedAt: 0,
      progressRaf: 0,
      hovering: false,
      lastKey: '',
      lastAt: 0
    }
  };

  const HOVER_DWELL_MS = 60;
  const HOVER_SUPPRESS_MS = 220;
  const roomIdCache = new Map();
  const roomInitInflight = new Map();
  const recentReplyMeta = new Map();
  const emoteMap = { emoticon: {} };
  const dmState = {
    item: null,
    doc: null,
    menu: null,
    px: -1,
    py: -1,
    suppressUntil: 0,
    armTimer: 0,
    armItem: null,
    primeTimer: 0,
    prime: null
  };

  installEarlyPatches();

  try {
    runtime.queueDanmaku = queueDanmaku;
    runtime.copyText = copyText;
    runtime.setStatus = setStatus;
    runtime.clearHover = clearHover;
    runtime.dmState = dmState;
    runtime.hitDanmakuItemAt = hitDanmakuItemAt;
    window.__BLEX__ = runtime;
    runtime.renderSendLog = renderSendLog;
    runtime.clearSendLog = clearSendLog;
    runtime.onManualSendStart = onManualSendStart;
    runtime.onSendResult = onSendResult;
    runtime.syncSendLogRoom = syncSendLogRoom;
    runtime.markTextFailed = markTextFailed;
    runtime.clearTextFailed = clearTextFailed;
    runtime.checkSentOnServer = checkSentOnServer;
    runtime.readRowPayload = readRowPayload;
    runtime.loadEmoteMap = loadEmoteMap;
    runtime.danmakuPayloadFromItem = danmakuPayloadFromItem;
    runtime.emoteMap = emoteMap;
    runtime.installPlayerDanmakuMenu = installPlayerDanmakuMenu;
    runtime.showPlayerMenu = showPlayerMenu;
    runtime.pauseDanmakuItem = pauseDanmakuItem;
    runtime.resumeDanmakuItem = resumeDanmakuItem;
    runtime.tryPatchDanmakuEngine = tryPatchDanmakuEngine;
    runtime.confirmOwnDanmaku = confirmOwnDanmaku;
    runtime.showSendFailToast = showSendFailToast;
    runtime.fillChatInput = fillChatInput;
    runtime.captureDanmakuAnchor = captureDanmakuAnchor;
    runtime.enqueueSplitBatch = enqueueSplitBatch;
    runtime.splitDanmakuSegments = splitDanmakuSegments;
    runtime.danmakuUnits = danmakuUnits;
    runtime.togglePanel = togglePanel;
    runtime.closePanelIfOpen = closePanelIfOpen;
    runtime.closeMemePicker = closeMemePicker;
    runtime.closeScPopover = closeScPopover;
    if (isTopFrame()) {
      const pageWin = getPageWindow();
      if (pageWin) {
        // 仅暴露无敏感配置的跨 iframe 桥接方法
        pageWin.__BLEX_BRIDGE__ = Object.freeze({
          queueDanmaku: queueDanmaku,
          copyText: copyText,
          setStatus: setStatus,
          confirmOwnDanmaku: confirmOwnDanmaku,
          showSendFailToast: showSendFailToast,
          closePanelIfOpen: closePanelIfOpen,
          closeMemePicker: closeMemePicker,
          closeScPopover: closeScPopover,
          captureDanmakuAnchor: captureDanmakuAnchor,
          onManualSendStart: onManualSendStart,
          onSendResult: onSendResult,
          enqueueSplitBatch: enqueueSplitBatch,
          isSplitBatchActive: () => !!(runtime.batchRunning || runtime.batchQueue.length || runtime.batchPopconfirmEl)
        });
      }
    }
    runtime.setConfig = function (patch) {
      runtime.config = normalizeConfig({ ...runtime.config, ...(patch || {}) });
      saveConfig(runtime.config);
      if (trimSendLogInPlace()) saveSendLogForCurrentRoom();
      if (trimScLogInPlace()) saveScLogForCurrentRoom();
      applyFeatureState();
      scheduleQuality();
      if (!runtime.config.autoWebFullscreen) clearWebModeTimer();
      syncPanelFromConfig(true);
      renderSendLog();
      renderScLog();
      updatePanelMeta();
      return runtime.config;
    };
  } catch (error) { /* ignore */ }

  const FAB_MARGIN = 12;
  const WIN_MARGIN = 12;
  const DRAG_THRESHOLD = 5;

  const INSTANT_FIELD_LABELS = {
    autoWebFullscreen: '自动网页全屏',
    autoHighestQuality: '自动最高画质',
    playerDanmakuMenuEnabled: '弹幕悬停菜单',
    plusOneButtonsEnabled: '列表 +1 按钮',
    copyButtonsEnabled: '列表复制按钮',
    sendConfirmEnabled: '发送回流校验',
    longDanmakuSplitEnabled: '超长弹幕分段发送',
    blockOfficialChatToast: '屏蔽官方输入框提示',
    hideKeywordEnabled: '本地关键词屏蔽'
  };

  const UI_ICONS = {
    brand: '<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M7.5 4.5 10 7m6.5-2.5L14 7"/><rect x="3.5" y="7" width="17" height="12.5" rx="3.2"/><path d="M9.5 12v2.5m5-2.5v2.5"/></svg>',
    play: '<svg viewBox="0 0 24 24" aria-hidden="true"><rect x="3" y="4.5" width="18" height="13" rx="2.5"/><path d="M10.2 8.7 15 11l-4.8 2.3V8.7ZM8 20h8"/></svg>',
    danmaku: '<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M4 6.5A2.5 2.5 0 0 1 6.5 4h11A2.5 2.5 0 0 1 20 6.5v7.5a2.5 2.5 0 0 1-2.5 2.5H10l-4.2 3.2A.6.6 0 0 1 4.8 19v-2.5H6.5A2.5 2.5 0 0 1 4 14V6.5Z"/><path d="M8 9h8M8 12.2h5"/></svg>',
    mod: '<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M12 3.5 5 6.3v5.4c0 4.3 2.9 7.5 7 8.8 4.1-1.3 7-4.5 7-8.8V6.3L12 3.5Z"/><path d="M9.5 12.2 11.3 14l3.5-3.8"/></svg>',
    logs: '<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M4.5 6.5h15M4.5 12h15M4.5 17.5h10"/><circle cx="18.5" cy="17.5" r="2"/></svg>',
    sc: '<svg viewBox="0 0 24 24" aria-hidden="true"><rect x="3.5" y="4.5" width="17" height="12.5" rx="2.8"/><path d="M8.5 17v3.2l3.8-3.2M9.2 8.2 12 11l2.8-2.8M9 11.4h6M9 13.7h6M12 11v4.2"/></svg>',
    reconnect: '<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M21 12a9 9 0 1 1-9-9c2.52 0 4.93 1 6.74 2.74L21 8"/><path d="M21 3v5h-5"/></svg>',
    send: '<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M20.5 4.5 10 14.8"/><path d="M20.5 4.5 14 20l-4-5.2L4.5 11l16-6.5Z"/></svg>',
    reset: '<svg viewBox="0 0 24 24" aria-hidden="true"><circle cx="12" cy="12" r="7"/><path d="M12 3v3m0 12v3M3 12h3m12 0h3"/><circle cx="12" cy="12" r="1.5" fill="currentColor"/></svg>',
    close: '<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M6.5 6.5 17.5 17.5M17.5 6.5l-11 11"/></svg>',
    chevron: '<svg viewBox="0 0 24 24" aria-hidden="true"><path d="m7 10 5 5 5-5"/></svg>',
    alert: '<svg viewBox="0 0 24 24" aria-hidden="true"><circle cx="12" cy="12" r="9"/><path d="M12 7.8v5.2m0 3.2h.01"/></svg>',
    refill: '<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M9 14 4 9l5-5"/><path d="M4 9h10.5a5.5 5.5 0 0 1 0 11H11"/></svg>',
    meme: '<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M4.5 6.5A2.5 2.5 0 0 1 7 4h10a2.5 2.5 0 0 1 2.5 2.5v7A2.5 2.5 0 0 1 17 16h-6.2l-3.8 3a.5.5 0 0 1-.8-.4V16H7a2.5 2.5 0 0 1-2.5-2.5v-7Z"/><path d="M9.5 9.2h.01M14.5 9.2h.01M9.4 12.2c.8.9 1.7 1.3 2.6 1.3s1.8-.4 2.6-1.3"/></svg>',
    dice: '<svg viewBox="0 0 24 24" aria-hidden="true"><rect x="4" y="4" width="16" height="16" rx="3"/><circle cx="9" cy="9" r="1.2" fill="currentColor" stroke="none"/><circle cx="15" cy="9" r="1.2" fill="currentColor" stroke="none"/><circle cx="12" cy="12" r="1.2" fill="currentColor" stroke="none"/><circle cx="9" cy="15" r="1.2" fill="currentColor" stroke="none"/><circle cx="15" cy="15" r="1.2" fill="currentColor" stroke="none"/></svg>',
    copy: '<svg viewBox="0 0 24 24" aria-hidden="true"><rect x="9" y="9" width="11" height="11" rx="2"/><path d="M5 15H4.5A1.5 1.5 0 0 1 3 13.5v-9A1.5 1.5 0 0 1 4.5 3h9A1.5 1.5 0 0 1 15 4.5V5"/></svg>',
    grip: '<svg viewBox="0 0 16 16" aria-hidden="true"><circle cx="5.5" cy="4" r="1.1" fill="currentColor"/><circle cx="10.5" cy="4" r="1.1" fill="currentColor"/><circle cx="5.5" cy="8" r="1.1" fill="currentColor"/><circle cx="10.5" cy="8" r="1.1" fill="currentColor"/><circle cx="5.5" cy="12" r="1.1" fill="currentColor"/><circle cx="10.5" cy="12" r="1.1" fill="currentColor"/></svg>'
  };

  const uiState = {
    fabX: 0,
    fabY: 0,
    panelX: 0,
    panelY: 0,
    suppressFabClickUntil: 0,
    snapTimer: 0,
    sliderSaveTimer: 0,
    viewportGuardInstalled: false,
    clampRaf: 0,
    openRaf: 0
  };

  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', start, { once: true });
  else start();

  function start() {
    try {
      injectStyle();
      resolveIdentity();
      fetchMyName();
      fetchRoomDanmuUnitLimit();
      installSendHook();
      installSelfBorderHook();
      createPanel();
      installPlayerHook();
      installPlayerDanmakuMenu();
      installInputFocusTracker();
      installChatInputEnhancer();
      installKeyboard();
      watchChat();
      loadEmoteMap();
      watchRoomChange();
      applyFeatureState();
      fetchActiveSuperChats(false);
      setStatus('已启动');
    } catch (error) { logError('start failed', error); }
  }

  // ---------------------------------------------------------------- 房间 / 身份
  function parseUrlRoomId() {
    const m = location.pathname.match(/\/(?:blanc\/)?(\d+)/);
    return m ? m[1] : '';
  }

  function loadRoomAliases() {
    const raw = readStorageRaw(ROOM_ALIAS_KEY);
    if (!raw) return {};
    try {
      const parsed = JSON.parse(raw);
      return parsed && typeof parsed === 'object' ? parsed : {};
    } catch (error) {
      return {};
    }
  }

  function saveRoomAlias(shortId, realId) {
    if (!shortId || !realId || shortId === realId) return;
    const aliases = loadRoomAliases();
    if (aliases[shortId] === realId) return;
    aliases[shortId] = realId;
    const keys = Object.keys(aliases);
    if (keys.length > 200) {
      keys.slice(0, keys.length - 200).forEach((k) => { delete aliases[k]; });
    }
    writeStorageRaw(ROOM_ALIAS_KEY, JSON.stringify(aliases));
  }

  function watchRoomChange() {
    let lastPath = location.pathname;
    setInterval(() => {
      if (location.pathname === lastPath) {
        // SPA 房间加载完 blanc iframe 后，将短号无缝升级为真实房间号并补挂发送拦截
        if (isTopFrame()) {
          tryHookChildFrameSends();
          scanChatInputEnhancers();
          const found = findRoomId();
          if (found && found !== runtime.roomId) {
            resolveIdentity({ isNavigation: false });
            fetchRoomDanmuUnitLimit();
            updatePanelMeta();
          }
        }
        return;
      }
      lastPath = location.pathname;
      const before = runtime.roomId;
      runtime.roomIdVerified = false;
      resolveIdentity({ isNavigation: true });
      if (runtime.roomId === before) return;
      log('room changed', before, '->', runtime.roomId);
      runtime.lastQuality = '';
      closeMemePicker();
      closeScPopover();
      runtime.roomDanmuUnitLimit = 0;
      runtime.roomDanmuLimitRoomId = '';
      abortAllSplitBatches('切换房间已中止未发分段');
      clearHover();
      emoteMap.loaded = false;
      emoteMap.roomId = '';
      loadEmoteMap();
      fetchRoomDanmuUnitLimit();
      tryPatchDanmakuEngine();
      tryHookChildFrameSends();
      installInputFocusTracker();
      scanChatInputEnhancers();
      scheduleQuality();
      runtime.webModeHandled = false;
      scheduleWebMode();
      fetchActiveSuperChats(false);
      updatePanelMeta();
    }, 2000);
  }

  function applyResolvedRoomId(realId, rawUrlId, opts) {
    if (!realId) return;
    const realStr = String(realId);
    const rawStr = rawUrlId ? String(rawUrlId) : '';
    if (rawStr) {
      roomIdCache.set(rawStr, realStr);
      if (rawStr !== realStr) saveRoomAlias(rawStr, realStr);
    }
    roomIdCache.set(realStr, realStr);
    // 若用户已经切走页面，丢弃过期结果
    if (rawStr && parseUrlRoomId() !== rawStr) return;
    const prev = runtime.roomId;
    runtime.roomId = realStr;
    runtime.roomIdVerified = true;
    if (isTopFrame()) {
      syncSendLogRoom(runtime.roomId, opts);
      syncScLogRoom(runtime.roomId, opts);
    }
    if (prev && prev !== runtime.roomId) {
      log('room id corrected', prev, '->', runtime.roomId);
      if (emoteMap.roomId && emoteMap.roomId !== runtime.roomId) {
        emoteMap.loaded = false;
        emoteMap.roomId = '';
        loadEmoteMap();
      }
      if (isTopFrame() && runtime.scInitialFetchedRoom !== runtime.roomId) fetchActiveSuperChats(false);
    }
    updatePanelMeta();
  }

  async function fetchRealRoomId(rawId) {
    const id = String(rawId || '').trim();
    if (!id) return '';
    if (roomIdCache.has(id)) return roomIdCache.get(id);
    if (roomInitInflight.has(id)) return roomInitInflight.get(id);
    const p = (async () => {
      try {
        const resp = await fetch('https://api.live.bilibili.com/room/v1/Room/room_init?id=' + encodeURIComponent(id), { credentials: 'include' });
        const data = await resp.json();
        const realId = data && data.code === 0 && data.data && data.data.room_id ? String(data.data.room_id) : '';
        if (realId) {
          roomIdCache.set(id, realId);
          roomIdCache.set(realId, realId);
          if (id !== realId) saveRoomAlias(id, realId);
          return realId;
        }
      } catch (error) { logError('room_init', error); }
      return '';
    })();
    roomInitInflight.set(id, p);
    try { return await p; } finally { roomInitInflight.delete(id); }
  }

  function resolveIdentity(opts) {
    runtime.csrf = getCookie('bili_jct');
    runtime.myUid = getCookie('DedeUserID');
    const urlId = parseUrlRoomId();
    const exact = findRoomId();
    if (exact) {
      applyResolvedRoomId(exact, urlId, opts);
      return true;
    }
    const aliases = urlId ? loadRoomAliases() : {};
    const aliasedId = urlId && aliases[urlId] ? String(aliases[urlId]) : '';
    if (aliasedId) roomIdCache.set(urlId, aliasedId);
    runtime.roomId = aliasedId || urlId;
    runtime.roomIdVerified = false;
    if (isTopFrame()) {
      syncSendLogRoom(runtime.roomId, opts);
      syncScLogRoom(runtime.roomId, opts);
    }
    // 同步拿不到真实长号时（SPA 抢跑或无 __NEPTUNE_IS_MY_WAIFU__ / blanc iframe），异步用 room_init 兜底换长号
    if (urlId) {
      fetchRealRoomId(urlId).then((realId) => {
        if (realId) applyResolvedRoomId(realId, urlId, { isNavigation: false });
      });
    }
    return false;
  }

  function findRoomId() {
    const st = getPageWindow().__NEPTUNE_IS_MY_WAIFU__ || {};
    const cands = [
      st.roomInfoRes && st.roomInfoRes.data && st.roomInfoRes.data.room_info && st.roomInfoRes.data.room_info.room_id,
      st.roomInitRes && st.roomInitRes.data && st.roomInitRes.data.room_id,
      st.room_id
    ];
    const hit = cands.find(Boolean);
    if (hit) return String(hit);
    // 当前文档本身就是 /blanc/<roomid> iframe 时，路径里的就是真实房间号
    const selfBlanc = /^\/blanc\/(\d+)/.exec(location.pathname || '');
    if (selfBlanc) return selfBlanc[1];
    // SPA / 活动壳页不挂 __NEPTUNE_IS_MY_WAIFU__，URL 里可能是短号 → 读播放器 iframe 的 /blanc/<roomid>
    try {
      const frames = Array.prototype.slice.call(document.querySelectorAll('iframe'));
      for (let i = 0; i < frames.length; i += 1) {
        const m = /\/blanc\/(\d+)/.exec(frames[i].src || '');
        if (m) return m[1];
      }
    } catch (error) { /* ignore */ }
    const urlId = parseUrlRoomId();
    if (urlId && roomIdCache.has(urlId)) return roomIdCache.get(urlId);
    return '';
  }

  function currentRoomId() {
    return findRoomId() || runtime.roomId || parseUrlRoomId();
  }

  async function getVerifiedRoomId() {
    const exact = findRoomId();
    if (exact) {
      if (runtime.roomId !== exact || !runtime.roomIdVerified) applyResolvedRoomId(exact, parseUrlRoomId());
      return exact;
    }
    const urlId = parseUrlRoomId();
    if (urlId) {
      const realId = await fetchRealRoomId(urlId);
      if (realId) {
        applyResolvedRoomId(realId, urlId);
        return realId;
      }
    }
    return currentRoomId();
  }

  function getPlayer() {
    if (runtime.patchedPlayer && runtime.patchedPlayer.getPlayerInfo) return runtime.patchedPlayer;
    const p = getPageWindow().livePlayer;
    return p && typeof p.getPlayerInfo === 'function' ? p : null;
  }

  function playerInfo() {
    try { const p = getPlayer(); return p ? p.getPlayerInfo() : null; } catch (error) { return null; }
  }

  // ---------------------------------------------------------------- 早期补丁
  function installEarlyPatches() {
    try { installSendHook(); } catch (error) { logError('send hook', error); }
  }
  // ---------------------------------------------------------------- 播放器
  function installPlayerHook() {
    let tries = 0;
    const hook = () => {
      const p = getPlayer();
      if (p) {
        runtime.patchedPlayer = p;
        scheduleQuality();
        scheduleWebMode();
        return;
      }
      if (tries++ < 60) setTimeout(hook, 500);
    };
    hook();
  }

  function scheduleQuality() {
    runtime.qualityTimers.forEach(clearTimeout);
    runtime.qualityTimers = [];
    if (!runtime.config.autoHighestQuality) return;
    runtime.qualityTimers = QUALITY_RETRY_DELAYS.map((delay) => setTimeout(() => {
      applyHighestQuality().catch((error) => logError('quality', error));
    }, delay));
  }

  async function applyHighestQuality(force) {
    if (!force && !runtime.config.autoHighestQuality) return false;
    const player = getPlayer();
    const info = playerInfo();
    if (!player || !info) return false;
    const cands = (info.qualityCandidates || []).filter((c) => c && c.qn != null && String(c.qn) !== '-1');
    if (!cands.length) { setStatus('当前房间无画质候选'); return false; }
    const best = cands.map((c) => ({ qn: String(c.qn), desc: String(c.desc || ''), score: scoreQuality(String(c.desc || '')) }))
      .sort((a, b) => b.score - a.score)[0];
    if (!best) return false;
    if (String(info.quality) === best.qn) { runtime.lastQuality = best.qn; return true; }
    try {
      await player.switchQualityAsync(best.qn);
      await sleep(700);
      const after = playerInfo();
      if (after && String(after.quality) === best.qn) {
        runtime.lastQuality = best.qn;
        setStatus('画质：' + (best.desc || best.qn));
        return true;
      }
      setStatus('画质切换未生效：' + (best.desc || best.qn));
    } catch (error) { setStatus('画质切换异常'); }
    return false;
  }

  function scoreQuality(text) {
    let score = 0;
    if (text.includes('原画')) score = 100000;
    else if (text.includes('蓝光')) score = 90000;
    else if (text.includes('超清')) score = 80000;
    else if (text.includes('高清')) score = 70000;
    else if (text.includes('流畅')) score = 10000;
    const res = text.match(/(\d{3,4})\s*[pP]/);
    if (res) score += Number(res[1]);
    if (/高帧率|高刷/.test(text)) score += 2000;
    if (/自动/.test(text)) score -= 500000;
    return score;
  }

  function clearWebModeTimer() {
    clearTimeout(runtime.webModeTimer);
    runtime.webModeTimer = 0;
  }

  function markWebModeHandled() {
    runtime.webModeHandled = true;
    runtime.webModeToken += 1;
    clearWebModeTimer();
  }

  function webFullscreenBodies() {
    const out = [];
    if (document.body) out.push(document.body);
    try {
      const frames = Array.prototype.slice.call(document.querySelectorAll('iframe'));
      for (let i = 0; i < frames.length; i += 1) {
        try {
          const d = frames[i].contentDocument;
          if (d && d.body && out.indexOf(d.body) < 0) out.push(d.body);
        } catch (error) { /* 跨域跳过 */ }
      }
    } catch (error) { /* ignore */ }
    return out;
  }

  function watchWebModeExit() {
    const bodies = webFullscreenBodies();
    for (let i = 0; i < bodies.length; i += 1) {
      const body = bodies[i];
      if (!body || runtime.webModeObservedBodies.has(body)) continue;
      runtime.webModeObservedBodies.add(body);
      let wasFull = body.classList.contains('player-full-win');
      try {
        const ViewMO = (body.ownerDocument && body.ownerDocument.defaultView && body.ownerDocument.defaultView.MutationObserver) || MutationObserver;
        const mo = new ViewMO(() => {
          const nowFull = body.classList.contains('player-full-win');
          if (wasFull && !nowFull) markWebModeHandled();
          if (wasFull !== nowFull) {
            wasFull = nowFull;
            updatePanelMeta();
          }
        });
        mo.observe(body, { attributes: true, attributeFilter: ['class'] });
      } catch (error) { /* ignore */ }
    }
  }

  function scheduleWebMode() {
    clearWebModeTimer();
    const token = ++runtime.webModeToken;
    if (!runtime.config.autoWebFullscreen || runtime.webModeHandled) return;
    watchWebModeExit();
    if (isWebFullscreen()) {
      markWebModeHandled();
      return;
    }

    let idx = 0;
    const step = () => {
      if (token !== runtime.webModeToken || !runtime.config.autoWebFullscreen || runtime.webModeHandled) {
        clearWebModeTimer();
        return;
      }
      if (idx >= WEB_MODE_ENTRY_DELAYS.length) {
        markWebModeHandled();
        return;
      }
      const delay = WEB_MODE_ENTRY_DELAYS[idx++];
      runtime.webModeTimer = setTimeout(async () => {
        runtime.webModeTimer = 0;
        if (token !== runtime.webModeToken || !runtime.config.autoWebFullscreen || runtime.webModeHandled) return;
        try {
          const ok = await ensureWebFullscreen(token);
          if (ok || runtime.webModeHandled || token !== runtime.webModeToken) {
            if (ok) markWebModeHandled();
            return;
          }
        } catch (error) { logError('webfullscreen', error); }
        step();
      }, delay);
    };
    step();
  }

  function isWebFullscreen() {
    // 活动壳直播间（如 /7777）的 player-full-win 挂在 blanc iframe 的 body 上，顶层 body 始终无此类
    return webFullscreenBodies().some((b) => b.classList.contains('player-full-win'));
  }

  async function ensureWebFullscreen(token) {
    if (!runtime.config.autoWebFullscreen || runtime.webModeHandled) return false;
    if (token != null && token !== runtime.webModeToken) return false;
    const player = getPlayer();
    if (!player) return false;
    watchWebModeExit();
    if (isWebFullscreen()) {
      markWebModeHandled();
      return true;
    }
    try {
      player.setFullscreenStatus(1);
      await sleep(700);
      watchWebModeExit();
      if (runtime.webModeHandled || (token != null && token !== runtime.webModeToken)) return false;
      const ok = isWebFullscreen();
      runtime.lastWebMode = ok;
      if (ok) {
        markWebModeHandled();
        updatePanelMeta();
        setStatus('已进入网页全屏', 'ok');
      }
      return ok;
    } catch (error) { logError('setFullscreenStatus', error); return false; }
  }

  // ---------------------------------------------------------------- 弹幕发送（接口）
  // 脚本直接调用 /msg/send 而不经过 livePlayer.sendDanmaku 时，B 站弹幕引擎不会走
  // userSendDanmaku（它会在渲染对象上设置 border:true / borderColor:0x66ffff / isMaster:true），
  // 而是走 WS 的 handleSocketMessage → danmaku.add(u, false)，导致自己发出的弹幕缺少官方蓝框。
  // 这里记录脚本发出的 rnd，并在 LiveDanmakuEngine.handleSocketMessage 收到对应自己的回流时
  // 补齐官方原生蓝框标记，同时保留原生聊天列表回显且不产生重复弹幕。
  function playerWindow() {
    const win = getPageWindow();
    try {
      const frames = Array.prototype.slice.call(win.document.querySelectorAll('iframe'));
      for (let i = 0; i < frames.length; i += 1) {
        try {
          const cw = frames[i].contentWindow;
          const cd = cw && cw.document;
          if (cw && ((cw.LiveDanmakuEngine && cw.LiveDanmakuEngine.default) || (cd && cd.querySelector('.danmaku-item-container, .web-player-danmaku')))) {
            return cw;
          }
        } catch (error) { /* 跨域跳过 */ }
      }
    } catch (error) { /* ignore */ }
    return win;
  }

  function sentRndBuckets() {
    const out = [];
    const add = (w) => {
      if (!w) return;
      try {
        if (!w.__blexSentRnds) w.__blexSentRnds = Object.create(null);
        if (out.indexOf(w.__blexSentRnds) < 0) out.push(w.__blexSentRnds);
      } catch (error) { /* ignore */ }
    };
    const win = getPageWindow();
    add(win);
    add(playerWindow());
    try { if (win.top && win.top !== win) add(win.top); } catch (error) { /* 跨域 */ }
    return out;
  }

  function nextSendRnd() {
    let rnd = Math.floor(Date.now() / 1000);
    const pWin = playerWindow();
    const pageRnd = Number((pWin && (pWin.DANMU_RND || (pWin.BilibiliLive && pWin.BilibiliLive.RND))) || 0);
    if (pageRnd && rnd === pageRnd) rnd -= 1;
    if (rnd <= runtime.lastSendRnd) rnd = runtime.lastSendRnd + 1;
    if (pageRnd && rnd === pageRnd) rnd += 1;
    if (rnd > 2147483647) rnd = (rnd % 2000000000) + 1;
    runtime.lastSendRnd = rnd;
    return String(rnd);
  }

  function recordSentRnd(rnd) {
    if (!rnd) return;
    const now = Date.now();
    const exp = now + SENT_RND_TTL_MS;
    sentRndBuckets().forEach((bucket) => {
      Object.keys(bucket).forEach((k) => { if (bucket[k] <= now) delete bucket[k]; });
      bucket[rnd] = exp;
    });
  }

  function clearSentRnd(rnd) {
    if (!rnd) return;
    sentRndBuckets().forEach((bucket) => { delete bucket[rnd]; });
  }

  function hasSentRnd(hostWin, rnd) {
    if (!rnd) return false;
    const now = Date.now();
    const check = (w) => {
      try {
        const b = w && w.__blexSentRnds;
        if (!b || !b[rnd]) return false;
        if (b[rnd] <= now) { delete b[rnd]; return false; }
        return true;
      } catch (error) { return false; }
    };
    if (check(hostWin)) return true;
    try { if (hostWin && hostWin.top && hostWin.top !== hostWin && check(hostWin.top)) return true; } catch (error) { /* 跨域 */ }
    return false;
  }

  function notifyOwnDanmakuEcho(ev) {
    if (!ev || (!ev.text && !ev.emoticonUnique)) return;
    try { confirmOwnDanmaku(ev); } catch (error) { /* ignore */ }
    const b = topBridge();
    if (b && b.confirmOwnDanmaku) {
      try { b.confirmOwnDanmaku(ev); } catch (error) { /* ignore */ }
    }
  }

  function replyMetaBuckets(hostWin) {
    const out = [recentReplyMeta];
    const add = (w) => {
      if (!w) return;
      try {
        if (!w.__blexReplyMeta) w.__blexReplyMeta = new Map();
        if (out.indexOf(w.__blexReplyMeta) < 0) out.push(w.__blexReplyMeta);
      } catch (error) { /* ignore */ }
    };
    add(hostWin);
    add(playerWindow());
    add(getPageWindow());
    return out;
  }

  function rememberDanmakuReplyMeta(ev, hostWin) {
    if (!ev || !ev.replyMid || ev.replyMid === '0') return;
    const now = Date.now();
    const info = {
      replyMid: String(ev.replyMid),
      replyAttr: Number(ev.replyAttr) || 0,
      replyUname: String(ev.replyUname || ''),
      at: now
    };
    replyMetaBuckets(hostWin).forEach((bucket) => {
      try {
        if (ev.idStr) bucket.set('id:' + ev.idStr, info);
        if (ev.emoticonUnique) bucket.set('em:' + ev.emoticonUnique, info);
        if (ev.text) bucket.set('tx:' + ev.text, info);
        if (bucket.size > 300) {
          const cutoff = now - 90000;
          for (const [k, v] of bucket.entries()) {
            if (!v || v.at < cutoff) bucket.delete(k);
          }
          if (bucket.size > 300) {
            const drop = bucket.size - 200;
            let n = 0;
            for (const k of bucket.keys()) {
              bucket.delete(k);
              if (++n >= drop) break;
            }
          }
        }
      } catch (error) { /* ignore */ }
    });
  }

  function lookupDanmakuReplyMeta(idStr, text, emoticonUnique) {
    const now = Date.now();
    const buckets = replyMetaBuckets(null);
    const check = (key) => {
      if (!key) return null;
      for (let i = 0; i < buckets.length; i += 1) {
        try {
          const v = buckets[i].get(key);
          if (!v) continue;
          if (now - v.at > 90000) { buckets[i].delete(key); continue; }
          return v;
        } catch (error) { /* ignore */ }
      }
      return null;
    };
    return (idStr && check('id:' + idStr)) ||
      (emoticonUnique && check('em:' + emoticonUnique)) ||
      (text && check('tx:' + text)) ||
      null;
  }

  function patchDanmakuEngineIn(hostWin) {
    try {
      const proto = hostWin && hostWin.LiveDanmakuEngine && hostWin.LiveDanmakuEngine.default && hostWin.LiveDanmakuEngine.default.prototype;
      if (!proto || typeof proto.handleSocketMessage !== 'function') return false;
      if (proto.handleSocketMessage.__blexSelfBorder) return true;

      const origHSM = proto.handleSocketMessage;
      const wrapped = function (e, n) {
        try {
          if (this && this.danmaku) {
            runtime.danmakuEngine = this;
            try { hostWin.__blexDanmakuEngine = this; } catch (error) { /* ignore */ }
          }
          if (e && typeof e.cmd === 'string' && e.cmd.startsWith('DANMU_MSG') && Array.isArray(e.info)) {
            const rawRnd = e.info[0] && e.info[0][5];
            const rnd = rawRnd != null ? String(rawRnd) : '';
            const uid = String(
              (e.info[0] && e.info[0][15] && e.info[0][15].user && e.info[0][15].user.uid) ||
              (e.info[2] && e.info[2][0]) || ''
            );
            const myUid = String((this && this.opts && this.opts.userId) || runtime.myUid || '');
            const anonUid = e.info[0] && e.info[0][15] && e.info[0][15].user && e.info[0][15].user.anon && e.info[0][15].user.anon.anon_uid;
            const pageAnon = hostWin.BilibiliLive && hostWin.BilibiliLive.ANON_UID;
            const isMine = (myUid && uid === myUid) || (pageAnon && (anonUid === pageAnon || uid === String(pageAnon)));

            const ev = parseDanmaku(e);
            if (ev && ev.replyMid) rememberDanmakuReplyMeta(ev, hostWin);
            if (isMine && ev && (ev.text || ev.emoticonUnique)) {
              // 复用页面原生弹幕通道确认自己的回流，无需额外独立 WS
              ev.uid = runtime.myUid || myUid || ev.uid;
              notifyOwnDanmakuEcho(ev);
            }

            if (isMine && hasSentRnd(hostWin, rnd)) {
              const dm = this && this.danmaku;
              const origAdd = dm && typeof dm.add === 'function' ? dm.add : null;
              if (origAdd) {
                dm.add = function (item) {
                  dm.add = origAdd;
                  if (item && typeof item === 'object') {
                    item.border = true;
                    item.borderColor = SELF_BORDER_COLOR;
                    item.isMaster = true;
                  }
                  return origAdd.call(this, item, true);
                };
              }
              try {
                // 去掉 DANMU_MSG:4:0:2:... 中的采样限流位，确保自己发出的弹幕一定在播放器上屏
                const msg = e.cmd === 'DANMU_MSG' ? e : Object.assign({}, e, { cmd: 'DANMU_MSG' });
                const handler = n ? Object.assign({}, n, {
                  isBlocked: () => false,
                  emitDanmaku: typeof n.emitDanmaku === 'function' ? n.emitDanmaku.bind(n) : n.emitDanmaku,
                  toRender: typeof n.toRender === 'function' ? n.toRender.bind(n) : n.toRender
                }) : n;
                return origHSM.call(this, msg, handler);
              } finally {
                if (dm && origAdd && dm.add !== origAdd) dm.add = origAdd;
              }
            }
          }
        } catch (error) { logError('selfBorder hook', error); }
        return origHSM.apply(this, arguments);
      };
      wrapped.__blexSelfBorder = true;
      proto.handleSocketMessage = wrapped;
      log('self border hook installed');
      return true;
    } catch (error) {
      return false;
    }
  }

  function tryPatchDanmakuEngine() {
    const win = getPageWindow();
    const pWin = playerWindow();
    let patched = patchDanmakuEngineIn(pWin);
    if (win !== pWin) patched = patchDanmakuEngineIn(win) || patched;
    return patched;
  }

  function installSelfBorderHook() {
    if (runtime.selfBorderHooked) return;
    runtime.selfBorderHooked = true;
    let tries = 0;
    const poll = () => {
      if (tryPatchDanmakuEngine()) return;
      if (tries++ < 120) setTimeout(poll, 500);
    };
    poll();
  }

  function getOfficialDanmakuColor(vm) {
    try {
      const read = (v) => {
        const raw = v && v.$store && v.$store.getters && v.$store.getters.baseInfoUser && v.$store.getters.baseInfoUser.danmakuColor;
        if (raw == null || raw === '') return 0;
        if (typeof raw === 'number' && Number.isFinite(raw) && raw > 0) return Math.round(raw);
        return hexToIntColor(raw);
      };
      if (vm) {
        const c = read(vm);
        if (c > 0) return c;
      }
      const docs = accessibleDocs();
      for (let i = 0; i < docs.length; i += 1) {
        const p = docs[i].querySelector('#chat-control-panel-vm');
        const v = p && (p.__vue__ || (p.wrappedJSObject && p.wrappedJSObject.__vue__));
        const c = read(v);
        if (c > 0) return c;
      }
    } catch (error) { /* ignore */ }
    return 16777215;
  }

  async function apiSend(text, color, extra) {
    // 优先使用已解析/room_init 校验过的真实长房间号，避免短号发送失败
    const roomId = await getVerifiedRoomId();
    if (!roomId) return { ok: false, message: '缺少房间号' };
    const csrf = runtime.csrf || getCookie('bili_jct');
    if (!csrf) return { ok: false, message: '未登录（无 bili_jct）' };

    tryPatchDanmakuEngine();
    const rnd = nextSendRnd();

    const body = new URLSearchParams();
    body.set('bubble', '0');
    body.set('msg', replaceInputNewlinesWithSpace(text));
    body.set('color', String(color != null ? color : getOfficialDanmakuColor()));
    body.set('mode', String((extra && extra.mode) || '1'));
    body.set('fontsize', '25');
    body.set('rnd', rnd);
    body.set('roomid', roomId);
    body.set('csrf', csrf);
    body.set('csrf_token', csrf);

    if (extra && extra.replyMid && String(extra.replyMid) !== '0') {
      body.set('reply_mid', String(extra.replyMid));
      body.set('reply_attr', String(Number(extra.replyAttr) || 0));
      if (extra.replayDmid) body.set('replay_dmid', String(extra.replayDmid));
    }

    // 表情弹幕：实实测正确参数为 msg=emoticon_unique + dm_type=1 + emoticon_unique
    // （只传显示文字会返回 10203 表情发送失败~）
    if (extra && extra.emoticon) {
      const unique = extra.emoticonUnique || extra.fileId || '';
      if (!unique) return { ok: false, message: '缺表情标识' };
      body.set('msg', unique);
      body.set('dm_type', '1');
      body.set('emoticon_unique', unique);
    }

    // 先记 rnd 再发请求：WS 回流有时比 HTTP 响应更早到达
    recordSentRnd(rnd);

    try {
      const resp = await fetch('https://api.live.bilibili.com/msg/send', {
        method: 'POST',
        credentials: 'include',
        headers: { 'Content-Type': 'application/x-www-form-urlencoded' },
        body
      });
      const data = await resp.json();
      const blocked = blockedReasonFromApi(data);
      if (blocked) {
        clearSentRnd(rnd);
        return { ok: false, code: 0, message: blocked };
      }
      if (data && data.code === 0) return { ok: true, data };
      clearSentRnd(rnd);
      return { ok: false, code: data && data.code, message: (data && (data.message || data.msg)) || ('code ' + (data && data.code)) };
    } catch (error) {
      clearSentRnd(rnd);
      return { ok: false, message: '网络异常' };
    }
  }

  // ---------------------------------------------------------------- 发送拦截
  // 不管是脚本发的还是用户在 B 站原生输入框（含 blanc iframe）里手动发的，只要走 /msg/send 就纳入记录与判定。
  // 绿站对敏感词弹幕同样返回 code 0，所以只能靠回流与服务端记录判定真实结果。
  function installSendHookIn(win) {
    if (!win || win.__blexSendHooked) return;
    win.__blexSendHooked = true;

    const nativeFetch = win.fetch;
    if (nativeFetch && !nativeFetch.__blexSend) {
      const wrapped = function (input, init) {
        let isSendApi = false;
        let payload = null;
        let asyncPayloadPromise = null;
        try {
          const url = requestUrl(input);
          isSendApi = /\/msg\/send(?:\?|$)/.test(url);
          if (isSendApi) {
            if (init && init.body) payload = extractSendPayload(init.body);
            if (!payload && input && typeof input.clone === 'function') {
              asyncPayloadPromise = extractSendPayloadFromRequest(input);
            }
          }
        } catch (error) { /* ignore */ }

        const p = nativeFetch.apply(win, arguments);
        if (!isSendApi) return p;

        const handlePayload = (pl) => {
          if (!pl) return;
          notifyCaptureDanmakuAnchor();
          const logId = notifyManualSendStart(pl);
          p.then((resp) => {
            try {
              resp.clone().json()
                .then((d) => notifySendResult(pl, d, { logId: logId }))
                .catch(() => notifySendResult(pl, { code: (resp && resp.status) || -1, message: '响应解析失败' }, { logId: logId }));
            } catch (error) { /* ignore */ }
          }).catch(() => {
            notifySendResult(pl, { code: -1, message: '网络异常' }, { logId: logId });
          });
        };

        if (payload) {
          handlePayload(payload);
        } else if (asyncPayloadPromise) {
          asyncPayloadPromise.then(handlePayload).catch(() => {});
        }
        return p;
      };
      wrapped.__blexSend = true;
      win.fetch = wrapped;
    }

    const XHR = win.XMLHttpRequest;
    if (XHR && XHR.prototype && !XHR.prototype.__blexSendHooked) {
      const nativeOpen = XHR.prototype.open;
      const nativeSend = XHR.prototype.send;
      XHR.prototype.open = function (method, url) {
        try { this.__blexUrl = String(url || ''); } catch (error) { /* ignore */ }
        return nativeOpen.apply(this, arguments);
      };
      XHR.prototype.send = function (body) {
        try {
          if (/\/msg\/send(?:\?|$)/.test(this.__blexUrl || '')) {
            const payload = extractSendPayload(body);
            if (payload) {
              notifyCaptureDanmakuAnchor();
              const logId = notifyManualSendStart(payload);
              this.addEventListener('loadend', () => {
                let data = null;
                try { data = JSON.parse(this.responseText); } catch (error) { /* ignore */ }
                if (!data && this.status === 0) data = { code: -1, message: '网络异常' };
                notifySendResult(payload, data, { logId: logId });
              });
            }
          }
        } catch (error) { /* ignore */ }
        return nativeSend.apply(this, arguments);
      };
      XHR.prototype.__blexSendHooked = true;
    }
  }

  function tryHookChildFrameSends() {
    if (!isTopFrame()) return;
    try {
      const frames = Array.prototype.slice.call(document.querySelectorAll('iframe'));
      for (let i = 0; i < frames.length; i += 1) {
        try {
          const cw = frames[i].contentWindow;
          if (cw && cw.document) {
            installSendHookIn(cw);
          }
        } catch (error) { /* 跨域跳过 */ }
      }
    } catch (error) { /* ignore */ }
  }

  function installSendHook() {
    installSendHookIn(getPageWindow());
    tryHookChildFrameSends();
  }

  function extractSendPayload(body) {
    if (!body) return null;
    try {
      let msg = '';
      let roomId = '';
      let dmType = '';
      let emoticonUnique = '';
      if (typeof body === 'string') {
        if (body.charAt(0) === '{') {
          const j = JSON.parse(body);
          msg = normalizeText(j.msg || j.message || '');
          roomId = j.roomid != null ? String(j.roomid).trim() : (j.room_id != null ? String(j.room_id).trim() : '');
          dmType = String(j.dm_type || '').trim();
          emoticonUnique = String(j.emoticon_unique || '').trim();
        } else {
          const sp = new URLSearchParams(body);
          msg = normalizeText(sp.get('msg') || '');
          roomId = String(sp.get('roomid') || sp.get('room_id') || '').trim();
          dmType = String(sp.get('dm_type') || '').trim();
          emoticonUnique = String(sp.get('emoticon_unique') || '').trim();
        }
      } else if (body instanceof URLSearchParams || (body && typeof body.get === 'function')) {
        msg = normalizeText(body.get('msg') || '');
        roomId = String(body.get('roomid') || body.get('room_id') || '').trim();
        dmType = String(body.get('dm_type') || '').trim();
        emoticonUnique = String(body.get('emoticon_unique') || '').trim();
      }
      const emoticon = dmType === '1' || !!emoticonUnique || /^room_\d+_\d+$/.test(msg);
      const unique = emoticonUnique || (emoticon ? msg : '');
      if (!msg && !unique) return null;
      return {
        text: emoticon ? (msg && msg !== unique ? msg : '表情') : msg,
        roomId: roomId,
        emoticon: emoticon,
        emoticonUnique: unique
      };
    } catch (error) { /* ignore */ }
    return null;
  }

  async function extractSendPayloadFromRequest(input) {
    try {
      if (!input || typeof input.clone !== 'function') return null;
      const cloned = input.clone();
      const ct = (cloned.headers && typeof cloned.headers.get === 'function' && cloned.headers.get('content-type')) || '';
      if (/multipart\/form-data/i.test(ct) && typeof cloned.formData === 'function') {
        const fd = await cloned.formData();
        return extractSendPayload(fd);
      }
      const raw = await cloned.text();
      return extractSendPayload(raw);
    } catch (error) {
      return null;
    }
  }

  function normalizeSendPayloadInput(payloadOrText, roomIdFallback) {
    if (!payloadOrText) return null;
    if (typeof payloadOrText === 'string') {
      const clean = normalizeText(payloadOrText);
      if (!clean) return null;
      const emoticon = /^room_\d+_\d+$/.test(clean);
      return {
        text: emoticon ? '表情' : clean,
        roomId: String(roomIdFallback || '').trim(),
        emoticon: emoticon,
        emoticonUnique: emoticon ? clean : ''
      };
    }
    if (typeof payloadOrText === 'object') {
      const emoticon = !!payloadOrText.emoticon;
      const unique = String(payloadOrText.emoticonUnique || '').trim();
      const rawText = normalizeText(payloadOrText.text || '');
      const text = emoticon ? (rawText && rawText !== unique ? rawText : '表情') : rawText;
      if (!text && !unique) return null;
      return {
        text: text || '表情',
        roomId: String(payloadOrText.roomId || roomIdFallback || '').trim(),
        emoticon: emoticon,
        emoticonUnique: unique
      };
    }
    return null;
  }

  function notifyManualSendStart(payload) {
    if (!isTopFrame()) {
      const b = topBridge();
      if (b && b.onManualSendStart) {
        try { return b.onManualSendStart(payload); } catch (error) { /* fallback */ }
      }
    }
    return onManualSendStart(payload);
  }

  function notifySendResult(payload, data, meta) {
    if (!isTopFrame()) {
      const b = topBridge();
      if (b && b.onSendResult) {
        try { b.onSendResult(payload, data, meta); return; } catch (error) { /* fallback */ }
      }
    }
    onSendResult(payload, data, meta);
  }

  function onManualSendStart(payloadOrText, roomIdFallback) {
    const payload = normalizeSendPayloadInput(payloadOrText, roomIdFallback);
    if (!payload) return 0;
    if (payload.roomId && isTopFrame()) {
      applyResolvedRoomId(payload.roomId, parseUrlRoomId(), { isNavigation: false });
    }
    // 若与脚本队列刚发出的一条完全一致且正在 pending，复用该记录不重复建行
    const inflightScript = runtime.sendLog.find((e) => {
      if (e.reason === 'input' || e.api !== 'pending' || Date.now() - e.at >= 5000) return false;
      if (payload.emoticon && payload.emoticonUnique) return e.emoticon && e.fileId === payload.emoticonUnique;
      return !e.emoticon && e.text === payload.text;
    });
    if (inflightScript) return inflightScript.id;

    const entry = createSendLog(payload.text, 'input');
    if (payload.emoticon) {
      entry.emoticon = true;
      entry.fileId = payload.emoticonUnique;
    }
    entry.api = 'pending';
    saveSendLogForCurrentRoom();
    renderSendLog();
    return entry.id;
  }

  function blockedReasonFromApi(data) {
    if (!data || data.code !== 0) return '';
    const m = String(data.message || data.msg || '').trim().toLowerCase();
    if (m === 'f') return '触发屏蔽词';
    if (m === 'k') return '触发房间屏蔽词';
    if (m === 'fire') return '触发风控拦截';
    return '';
  }

  // 任何来源的发送结果：code 0 且无静默屏蔽标记 → 起回流与服务端核对；否则直接标失败
  function onSendResult(payloadOrText, data, meta) {
    const payload = normalizeSendPayloadInput(payloadOrText, meta && meta.roomId);
    if (!payload) return;
    const text = payload.text || '';
    const emoticon = !!payload.emoticon;
    const unique = payload.emoticonUnique || '';
    if (!text && !unique) return;
    if (payload.roomId && isTopFrame()) {
      applyResolvedRoomId(payload.roomId, parseUrlRoomId(), { isNavigation: false });
    }

    const blocked = blockedReasonFromApi(data);
    const ok = !!(data && data.code === 0 && !blocked);
    const logId = meta && meta.logId ? Number(meta.logId) : 0;
    let entry = (logId ? findSendLog(logId) : null) || runtime.sendLog.find((e) => {
      if (Date.now() - e.at >= 8000 || e.api === 'fail') return false;
      if (emoticon && unique) return e.emoticon && e.fileId === unique;
      return !e.emoticon && e.text === text;
    });
    // 分批串行发送由 sendAndConfirmBatchSegment 自行接管确认、重试与 Popconfirm，不重复弹单条 Toast
    if (entry && entry.reason === 'split') return;

    if (!ok) {
      if (!entry) {
        entry = createSendLog(text, 'input');
        if (emoticon) { entry.emoticon = true; entry.fileId = unique; }
      }
      entry.api = 'fail';
      entry.apiMessage = blocked || (data && (data.message || data.msg)) || ('code ' + (data && data.code));
      saveSendLogForCurrentRoom();
      renderSendLog();
      markTextFailed(entry.text, unique);
      showSendFailToast(entry.text, entry.apiMessage, { emoticon: !!(emoticon || entry.emoticon || unique) });
      setStatus('未发送成功：' + entry.text + (entry.apiMessage ? '（' + entry.apiMessage + '）' : ''), 'err');
      return;
    }

    // 脚本自己发的已经在队列里建过记录，不重复建
    if (!entry) {
      entry = createSendLog(text, 'input');
      if (emoticon) { entry.emoticon = true; entry.fileId = unique; }
    }
    entry.api = 'ok';
    saveSendLogForCurrentRoom();
    renderSendLog();
    scheduleSendVerify(entry.id, entry.text, unique);
  }

  function queueDanmaku(text, reason, extra) {
    const limitUnits = getRoomDanmakuUnitLimit();
    const clean = (extra && extra.emoticon)
      ? normalizeText(text).slice(0, 40)
      : truncateToDanmakuUnits(normalizeText(text), limitUnits);
    if (!clean) return;
    const entry = createSendLog(clean, reason || 'manual');
    if (extra && extra.emoticon) {
      entry.emoticon = true;
      entry.fileId = extra.emoticonUnique || extra.fileId || '';
      saveSendLogForCurrentRoom();
    }
    runtime.sendQueue.push({ text: clean, reason: reason || 'manual', logId: entry.id, extra: extra || null });
    updatePanelMeta();
    runQueue();
  }

  // 从原生弹幕行里抽出 +1 所需信息（文字 / 表情）
  // 表情 url → emoticon_unique。飞行弹幕里的表情只有 <img src>，没有别的标识，
  // 所以必须靠 GetEmoticons 的 url 反查（列表行的 data-file-id 里也有同一份值）。
  function emoteKey(url) {
    return String(url || '').replace(/^https?:/, '').replace(/[?#].*$/, '');
  }

  function emoteUniqueByUrl(url) {
    return emoteMap.emoticon[emoteKey(url)] || '';
  }

  function rememberEmote(url, unique) {
    const k = emoteKey(url);
    if (k && unique) emoteMap.emoticon[k] = String(unique);
  }

  async function loadEmoteMap() {
    const roomId = await getVerifiedRoomId();
    if (!roomId) return;
    if (emoteMap.loaded && emoteMap.roomId === roomId) return;
    emoteMap.loaded = true;
    emoteMap.roomId = roomId;
    try {
      const j = await fetch('https://api.live.bilibili.com/xlive/web-ucenter/v2/emoticon/GetEmoticons?platform=pc&room_id=' + roomId,
        { credentials: 'include' }).then((r) => r.json());
      const packs = (j && j.data && j.data.data) || [];
      packs.forEach((p) => (p.emoticons || []).forEach((e) => rememberEmote(e.url, e.emoticon_unique)));
      log('emote map', roomId, Object.keys(emoteMap.emoticon).length);
    } catch (error) {
      emoteMap.loaded = false;
      logError('emote map', error);
    }
  }

  function isEmoticonRow(row) {
    if (!row) return false;
    return row.getAttribute('data-type') === '1' ||
      row.classList.contains('chat-emoticon') ||
      row.classList.contains('bulge-emoticon');
  }

  // 列表行里出现过的表情也顺手记进映射（补充 GetEmoticons 里没有的包裹表情），并读取 @回复 目标
  function readRowPayload(row) {
    if (!row) return null;
    const text = normalizeText(row.getAttribute('data-danmaku') || '');
    if (!text) return null;

    const rawReplyMid = String(row.getAttribute('data-replymid') || '').trim();
    const replyMid = rawReplyMid && rawReplyMid !== '0' ? rawReplyMid : '';
    let replyUname = '';
    if (replyMid) {
      const atEl = row.querySelector('.reply-uname, .at-uname, [class*="reply-uname"], .danmaku-item-right a');
      if (atEl) replyUname = normalizeText(atEl.textContent || '').replace(/^@/, '');
    }

    const isEmoticon = isEmoticonRow(row);
    if (!isEmoticon) {
      return {
        text: text,
        emoticon: false,
        replyMid: replyMid,
        replyAttr: 0,
        replyUname: replyUname
      };
    }

    const fileId = row.getAttribute('data-file-id') || '';
    const body = row.querySelector('.danmaku-item-right');
    const img = body && body.querySelector('img');
    if (img && fileId) rememberEmote(img.getAttribute('src') || img.src, fileId);
    return {
      text: text,
      emoticon: true,
      fileId: fileId,
      emoticonUnique: fileId,
      image: row.getAttribute('data-image') || (img ? img.getAttribute('src') : '') || '',
      replyMid: replyMid,
      replyAttr: 0,
      replyUname: replyUname
    };
  }

  // ---------------------------------------------------------------- 发送记录（按房间持久化缓存）
  // 每条弹幕一行：接口结果（code 0 / 错误码）+ WS 回流确认（自己 uid 的 DANMU_MSG）
  function getSendLogMaxItems() {
    const n = Number(runtime.config.sendLogMaxItems);
    return Number.isFinite(n) && n > 0
      ? clamp(Math.round(n), MIN_SEND_LOG_LIMIT, MAX_SEND_LOG_LIMIT)
      : DEFAULT_SEND_LOG_LIMIT;
  }

  function nextSendLogId() {
    runtime.sendLogSeq = (runtime.sendLogSeq + 1) % 1000;
    const cand = Date.now() * 1000 + runtime.sendLogSeq;
    const next = cand > runtime.sendLogLastId ? cand : runtime.sendLogLastId + 1;
    runtime.sendLogLastId = next;
    return next;
  }

  function resolveSendLogRoomId() {
    if (runtime.sendLogRoomId) return runtime.sendLogRoomId;
    const rid = findRoomId() || runtime.roomId || parseUrlRoomId();
    if (rid) runtime.sendLogRoomId = String(rid);
    return runtime.sendLogRoomId;
  }

  function serializeSendLogEntry(e) {
    const out = {
      id: Number(e.id) || 0,
      text: normalizeText(e.text || ''),
      reason: String(e.reason || 'input'),
      at: Number(e.at) || Date.now(),
      api: String(e.api || 'ok'),
      apiMessage: String(e.apiMessage || ''),
      echoed: !!e.echoed,
      echoedAt: Number(e.echoedAt) || 0
    };
    if (e.emoticon) out.emoticon = true;
    if (e.fileId) out.fileId = String(e.fileId);
    return out;
  }

  function normalizeStoredSendLogEntry(raw) {
    if (!raw || typeof raw !== 'object') return null;
    const text = normalizeText(raw.text || '');
    if (!text) return null;
    const rawAt = Number(raw.at);
    const at = Number.isFinite(rawAt) && rawAt > 0 ? Math.round(rawAt) : Date.now();
    const rawId = Number(raw.id);
    const echoed = !!raw.echoed;
    let api = ['ok', 'fail', 'noreflow', 'pending', 'queue'].includes(raw.api) ? raw.api : 'ok';
    let apiMessage = String(raw.apiMessage || '');
    // 上一次会话遗留的 pending / queue 记录，刷新后不会再收到响应，归一为未回流避免永久卡在待确认
    if (!echoed && (api === 'pending' || api === 'queue') && at < runtime.bootAt) {
      api = 'noreflow';
      if (!apiMessage) apiMessage = '刷新前未确认';
    }
    const entry = {
      id: Number.isFinite(rawId) && rawId > 0 ? rawId : nextSendLogId(),
      text: text,
      reason: String(raw.reason || 'input'),
      at: at,
      api: api,
      apiMessage: apiMessage,
      echoed: echoed,
      echoedAt: Number.isFinite(Number(raw.echoedAt)) ? Number(raw.echoedAt) : 0
    };
    if (raw.emoticon) entry.emoticon = true;
    if (raw.fileId) entry.fileId = String(raw.fileId);
    return entry;
  }

  function readPersistedSendLog(roomId) {
    const rid = String(roomId || '').trim();
    if (!rid) return [];
    const raw = readStorageRaw(SEND_LOG_KEY_PREFIX + rid);
    if (!raw) return [];
    try {
      const parsed = JSON.parse(raw);
      if (!Array.isArray(parsed)) return [];
      const out = [];
      for (let i = 0; i < parsed.length; i += 1) {
        const item = normalizeStoredSendLogEntry(parsed[i]);
        if (item) out.push(item);
      }
      out.sort((a, b) => (b.at - a.at) || (b.id - a.id));
      const limit = getSendLogMaxItems();
      if (out.length > limit) out.length = limit;
      return out;
    } catch (error) {
      logError('readPersistedSendLog ' + rid, error);
      return [];
    }
  }

  function sendLogSettleRank(e) {
    if (!e) return 0;
    if (e.echoed) return 5;
    if (e.api === 'fail') return 4;
    if (e.api === 'noreflow') return 3;
    if (e.api === 'ok') return 2;
    if (e.api === 'pending') return 1;
    return 0;
  }

  function mergeSendLogs(primary, secondary) {
    const byKey = new Map();
    const put = (item, preferOnTie) => {
      if (!item || !item.text) return;
      const key = item.at + '\0' + item.text;
      const existing = byKey.get(key);
      if (!existing) {
        byKey.set(key, item);
        return;
      }
      const rNew = sendLogSettleRank(item);
      const rOld = sendLogSettleRank(existing);
      if (rNew > rOld || (rNew === rOld && preferOnTie)) {
        byKey.set(key, item);
      }
    };
    (primary || []).forEach((item) => put(item, true));
    (secondary || []).forEach((item) => put(item, false));

    const merged = Array.from(byKey.values());
    merged.sort((a, b) => (b.at - a.at) || (b.id - a.id));
    const limit = getSendLogMaxItems();
    if (merged.length > limit) merged.length = limit;

    const usedIds = new Set();
    for (let i = 0; i < merged.length; i += 1) {
      const e = merged[i];
      if (!e.id || usedIds.has(e.id)) e.id = nextSendLogId();
      usedIds.add(e.id);
      if (e.id > runtime.sendLogLastId) runtime.sendLogLastId = e.id;
    }
    return merged;
  }

  function trimSendLogInPlace() {
    const limit = getSendLogMaxItems();
    if (runtime.sendLog.length > limit) {
      runtime.sendLog.length = limit;
      return true;
    }
    return false;
  }

  function saveSendLogForCurrentRoom() {
    if (!isTopFrame()) return;
    const rid = resolveSendLogRoomId();
    if (!rid) return;
    trimSendLogInPlace();
    const payload = runtime.sendLog.map(serializeSendLogEntry);
    writeStorageRaw(SEND_LOG_KEY_PREFIX + rid, JSON.stringify(payload));
  }

  function syncSendLogRoom(nextRoomId, opts) {
    if (!isTopFrame()) return;
    const target = String(nextRoomId || '').trim();
    const isNavigation = !!(opts && opts.isNavigation);
    const forceReload = !!(opts && opts.forceReload);

    if (!target) {
      if (isNavigation) {
        runtime.sendLog = [];
        runtime.sendLogRoomId = '';
        renderSendLog();
      }
      return;
    }

    if (target === runtime.sendLogRoomId && !forceReload) return;

    const prevRoomId = runtime.sendLogRoomId;
    const stored = readPersistedSendLog(target);

    if (isNavigation) {
      runtime.sendLogRoomId = target;
      runtime.sendLog = mergeSendLogs(stored, []);
      renderSendLog();
      return;
    }

    // 同一页面内从空房间号或短号升级到真实房间号，或手动点击刷新：合并并保留当前内存记录
    const currentUrlId = parseUrlRoomId();
    const upgradingShortId = !!(prevRoomId && prevRoomId !== target && prevRoomId === currentUrlId);
    const shortStored = upgradingShortId ? readPersistedSendLog(prevRoomId) : [];
    const baseMem = prevRoomId && prevRoomId !== target && !upgradingShortId ? [] : runtime.sendLog;
    const merged = mergeSendLogs(baseMem, shortStored.concat(stored));

    runtime.sendLogRoomId = target;
    runtime.sendLog = merged;
    if (upgradingShortId) {
      saveRoomAlias(prevRoomId, target);
      if (shortStored.length) writeStorageRaw(SEND_LOG_KEY_PREFIX + prevRoomId, '[]');
    }
    if (baseMem.length || shortStored.length) {
      saveSendLogForCurrentRoom();
    }
    renderSendLog();
  }

  function createSendLog(text, reason) {
    const entry = {
      id: nextSendLogId(),
      text: text,
      reason: reason,
      at: Date.now(),
      api: 'queue',
      apiMessage: '',
      echoed: false,
      echoedAt: 0
    };
    runtime.sendLog.unshift(entry);
    trimSendLogInPlace();
    saveSendLogForCurrentRoom();
    renderSendLog();
    return entry;
  }

  function findSendLog(id) {
    if (!id) return null;
    return runtime.sendLog.find((e) => e.id === id) || null;
  }

  function sendLogState(e) {
    if (e.api === 'fail') return 'fail';
    if (e.echoed) return 'ok';
    if (e.api === 'noreflow') return 'noreflow';
    if (e.api === 'ok') return Date.now() - e.at > 12000 ? 'noreflow' : 'wait';
    if (e.api === 'pending') return 'pending';
    return 'queue';
  }

  const SEND_LOG_LABEL = {
    ok: '已确认',
    wait: '等回流',
    noreflow: '未回流',
    fail: '发送失败',
    pending: '发送中',
    queue: '排队中'
  };

  function matchLogFilter(state, filter) {
    if (filter === 'ok') return state === 'ok';
    if (filter === 'pending') return state === 'wait' || state === 'pending' || state === 'queue';
    if (filter === 'fail') return state === 'fail' || state === 'noreflow';
    return true;
  }

  function renderSendLog() {
    updatePanelMeta();
    const cacheInfo = panelQuery('[data-role="log-cache-info"]');
    if (cacheInfo) {
      cacheInfo.textContent = '按房间缓存 · 已存 ' + runtime.sendLog.length + ' / ' + getSendLogMaxItems() + ' 条';
    }
    const box = panelQuery('#blex-send-log');
    if (!box) return;

    const counts = { all: runtime.sendLog.length, ok: 0, pending: 0, fail: 0 };
    runtime.sendLog.forEach((e) => {
      const s = sendLogState(e);
      if (s === 'ok') counts.ok += 1;
      else if (s === 'wait' || s === 'pending' || s === 'queue') counts.pending += 1;
      else counts.fail += 1;
    });

    panelQueryAll('[data-log-filter]').forEach((btn) => {
      const f = btn.dataset.logFilter || 'all';
      btn.classList.toggle('is-active', f === runtime.logFilter);
      const countEl = btn.querySelector('[data-role="filter-count"]');
      if (countEl) countEl.textContent = String(counts[f] || 0);
    });

    const filtered = runtime.sendLog.filter((e) => matchLogFilter(sendLogState(e), runtime.logFilter));
    if (!filtered.length) {
      const msg = runtime.sendLog.length
        ? '当前筛选条件下暂无匹配记录'
        : '暂无发送记录。通过 +1、分段发送、烂梗浮卡或直播间输入框手动发送弹幕后，这里会按房间持久化保存并追踪回流状态。';
      box.innerHTML = '<div class="blex-log-empty">' + escapeHtml(msg) + '</div>';
      return;
    }

    box.innerHTML = filtered.map((e) => {
      const state = sendLogState(e);
      const label = SEND_LOG_LABEL[state] || state;
      const extra = e.apiMessage ? ' · ' + e.apiMessage : '';
      const fullBadge = label + extra;
      return '<div class="blex-log-item blex-log-' + state + '">' +
        '<span class="blex-log-time" title="' + escapeHtml(formatFullTime(e.at)) + '">' + formatClock(e.at) + '</span>' +
        '<span class="blex-log-text" title="' + escapeHtml(e.text) + '">' + escapeHtml(e.text) + '</span>' +
        '<div class="blex-log-right">' +
        '<span class="blex-log-pill" title="' + escapeHtml(fullBadge) + '">' + escapeHtml(fullBadge) + '</span>' +
        '</div>' +
        '</div>';
    }).join('');
  }

  // ---------------------------------------------------------------- 自己的弹幕回显校验
  // 仅修改原有原生弹幕行的样式（加删除线/淡化 + 括号提示），绝不额外插入独立假行
  // 页面没暴露 userInfoRes 时用 nav 接口拿自己的昵称与 uid（只读请求）
  async function fetchMyName() {
    if (runtime.myName) return;
    try {
      const nav = await fetch('https://api.bilibili.com/x/web-interface/nav', { credentials: 'include' }).then((r) => r.json());
      if (nav && nav.data && nav.data.uname) {
        runtime.myName = String(nav.data.uname);
        if (runtime.myUid && String(nav.data.mid) !== String(runtime.myUid)) runtime.myUid = String(nav.data.mid);
      }
    } catch (error) { /* ignore */ }
  }

  // ⚠️ 弹幕列表 #chat-items 在 blanc iframe 里，不在顶层 document！
  // 早期所有列表相关逻辑都在顶层查询，结果全部空转（原生行永远找不到）。
  // 这里统一给出「弹幕列表所在文档」和查询入口。
  function chatDoc() {
    const frames = Array.from(document.querySelectorAll('iframe'));
    for (let i = 0; i < frames.length; i += 1) {
      try {
        const d = frames[i].contentDocument;
        if (d && d.querySelector('#chat-items')) return d;
      } catch (error) { /* 跨域跳过 */ }
    }
    return document;
  }

  function chatRoot() {
    return chatDoc().querySelector('#chat-items') || null;
  }

  function chatQueryAll(sel) {
    const root = chatRoot();
    if (!root) return [];
    if (sel === '#chat-items .chat-item' || sel === '#chat-items .chat-item.danmaku-item') {
      return Array.prototype.slice.call(root.querySelectorAll(sel.slice('#chat-items '.length)));
    }
    return Array.prototype.slice.call(chatDoc().querySelectorAll(sel));
  }

  // 弹幕列表真正的滚动容器是 #chat-history-list，不是 #chat-items
  function chatScroller() {
    const d = chatDoc();
    return d.querySelector('#chat-history-list') || d.querySelector('#chat-items') || null;
  }

  function scrollChatToBottom() {
    const box = chatScroller();
    if (!box) return;
    try { box.scrollTop = box.scrollHeight; } catch (error) { /* ignore */ }
  }

  // 原生弹幕行（由新到旧）：支持按文本或表情唯一标识 data-file-id 匹配
  function nativeRows(text, emoticonUnique) {
    const root = chatRoot();
    if (!root) return [];
    const target = text != null ? normalizeText(text) : null;
    const unique = emoticonUnique ? String(emoticonUnique) : '';
    const out = [];
    const rows = root.querySelectorAll('.chat-item.danmaku-item');
    for (let i = rows.length - 1; i >= 0; i -= 1) {
      const row = rows[i];
      if (runtime.myUid) {
        const rowUid = String(row.getAttribute('data-uid') || '').trim();
        if (rowUid !== String(runtime.myUid)) continue;
      }
      if (unique) {
        const fileId = row.getAttribute('data-file-id') || '';
        const rowText = normalizeText(row.getAttribute('data-danmaku') || '');
        const textMatch = target && target !== '表情' && rowText === target;
        if (fileId !== unique && !textMatch) continue;
      } else if (target != null && normalizeText(row.getAttribute('data-danmaku') || '') !== target) {
        continue;
      }
      out.push(row);
    }
    return out;
  }

  // 服务端真正回流的行：非本地乐观行（data-is-master!="true"），且带非 0 的 data-ts 与服务端标识（data-ct / data-id_str）
  function isServerConfirmedRow(row) {
    if (!row) return false;
    if (row.getAttribute('data-is-master') === 'true') return false;
    const rawTs = Number(row.getAttribute('data-ts') || 0);
    if (!(rawTs > 0)) return false;
    const ct = (row.getAttribute('data-ct') || '').trim();
    const idStr = (row.getAttribute('data-id_str') || '').trim();
    return !!(ct || idStr);
  }

  function isOptimisticOwnRow(row) {
    if (!row) return false;
    return row.getAttribute('data-is-master') === 'true' || Number(row.getAttribute('data-ts') || 0) === 0;
  }

  function pickFailTargetRow(text, emoticonUnique) {
    const rows = nativeRows(text, emoticonUnique);
    if (!rows.length) return null;
    // 优先命中最新的未标记本地乐观行；绝不误伤之前已确认成功的历史行
    const unmarkedOpt = rows.find((r) => r.dataset.blexFailed !== '1' && isOptimisticOwnRow(r));
    if (unmarkedOpt) return unmarkedOpt;
    const unmarkedNonConfirmed = rows.find((r) => r.dataset.blexFailed !== '1' && !isServerConfirmedRow(r));
    if (unmarkedNonConfirmed) return unmarkedNonConfirmed;
    return null;
  }

  // 直接修改页面原有弹幕行样式（文字加删除线、表情淡化 + 红色括号提示），绝不新建独立行
  function markRowFailed(row) {
    if (!row) return null;
    row.dataset.blexFailed = '1';
    row.classList.add('blex-row-failed');
    const body = row.querySelector('.danmaku-item-right');
    if (body) {
      if (isEmoticonRow(row)) {
        body.style.setProperty('opacity', '0.45', 'important');
      } else {
        body.style.setProperty('text-decoration', 'line-through', 'important');
        body.style.setProperty('color', '#9aa0a6', 'important');
      }
      if (!row.querySelector('.blex-own-tag')) {
        const doc = row.ownerDocument || document;
        const tag = doc.createElement('span');
        tag.className = 'blex-own-tag';
        tag.textContent = '（未发送成功）';
        tag.style.marginLeft = '2px';
        tag.style.color = '#d93025';
        tag.style.fontSize = '12px';
        body.insertAdjacentElement('afterend', tag);
      }
    }
    return row;
  }

  function markTextFailed(text, emoticonUnique) {
    const row = pickFailTargetRow(text, emoticonUnique);
    if (row) {
      markRowFailed(row);
      scrollChatToBottom();
      return row;
    }
    let tries = 0;
    const t = setInterval(() => {
      const hit = pickFailTargetRow(text, emoticonUnique);
      if (hit) {
        clearInterval(t);
        markRowFailed(hit);
        scrollChatToBottom();
        return;
      }
      if (++tries >= 12) clearInterval(t);
    }, 200);
    return null;
  }

  // 回流到了（真发出去了）：把可能存在的误判标记撤掉
  function clearTextFailed(text, emoticonUnique) {
    const target = text != null ? normalizeText(text) : null;
    const unique = emoticonUnique ? String(emoticonUnique) : '';
    const rows = chatQueryAll('#chat-items .chat-item[data-blex-failed="1"]');
    for (let i = 0; i < rows.length; i += 1) {
      const row = rows[i];
      if (unique) {
        const fileId = row.getAttribute('data-file-id') || '';
        const rowText = normalizeText(row.getAttribute('data-danmaku') || '');
        if (fileId !== unique && !(target && target !== '表情' && rowText === target)) continue;
      } else if (target != null && normalizeText(row.getAttribute('data-danmaku') || '') !== target) {
        continue;
      }
      delete row.dataset.blexFailed;
      row.classList.remove('blex-row-failed');
      const body = row.querySelector('.danmaku-item-right');
      if (body) {
        body.style.removeProperty('text-decoration');
        body.style.removeProperty('color');
        body.style.removeProperty('opacity');
      }
      const tag = row.querySelector('.blex-own-tag');
      if (tag) tag.remove();
    }
  }

  // 服务端记录里有没有这条（真正发了才进 gethistory，支持文字与表情唯一标识）
  async function checkSentOnServer(text, atMs, emoticonUnique) {
    const roomId = await getVerifiedRoomId();
    if (!roomId) return false;
    const unique = emoticonUnique ? String(emoticonUnique) : '';
    const target = normalizeText(text || '');
    try {
      const resp = await fetch('https://api.live.bilibili.com/xlive/web-room/v1/dM/gethistory?roomid=' + roomId + '&room_type=0', { credentials: 'include', cache: 'no-store' });
      const data = await resp.json();
      const roomList = (data && data.data && data.data.room) || [];
      const adminList = (data && data.data && data.data.admin) || [];
      const list = roomList.concat(adminList);
      const since = (atMs || Date.now()) / 1000 - 10;
      for (let i = list.length - 1; i >= 0; i -= 1) {
        const d = list[i];
        if (String(d.uid) !== String(runtime.myUid)) continue;
        const dUnique = String((d.emoticon && d.emoticon.emoticon_unique) || '');
        const matched = unique
          ? (dUnique === unique || (target && target !== '表情' && normalizeText(d.text) === target))
          : (normalizeText(d.text) === target);
        if (!matched) continue;
        const checkTs = Number(d.check_info && d.check_info.ts);
        const ts = checkTs > 0 ? checkTs : Date.parse(String(d.timeline || '').replace(' ', 'T')) / 1000;
        if (!Number.isFinite(ts) || ts >= since) return true;
      }
      return false;
    } catch (error) { return false; }
  }

  // 页面自己把这条弹幕渲染成「服务端确认行」= 服务端确实收到并回流了（被屏蔽的弹幕不会回流）。
  // 注意：B 站本地乐观插入的行带有 data-is-master="true"、data-ts="0"、data-ct=""，
  // 但它的 data-timestamp 是 13 位本地毫秒时间戳（非 0），绝不能拿 data-timestamp 当回流证据！
  function nativeEchoRow(text, atMs, emoticonUnique) {
    const rows = nativeRows(text, emoticonUnique);
    if (!rows.length) return null;
    const since = Number(atMs) || 0;
    for (let i = 0; i < rows.length; i += 1) {
      const row = rows[i];
      if (!isServerConfirmedRow(row)) continue;
      const rawTs = Number(row.getAttribute('data-ts') || 0);
      const tsMs = rawTs > 1e12 ? rawTs : rawTs * 1000;
      if (!(since > 0) || tsMs >= since - 10000) return row;
    }
    return null;
  }

  // 发送后延迟复查服务端：没记录 = 未发送成功
  function scheduleSendVerify(logId, text, emoticonUnique) {
    setTimeout(async () => {
      const entry = findSendLog(logId);
      if (entry && (entry.echoed || entry.api === 'fail')) return;
      const at = entry ? entry.at : Date.now();
      const unique = emoticonUnique || (entry && entry.fileId) || '';
      const confirm = () => {
        if (entry) {
          entry.echoed = true;
          entry.echoedAt = Date.now();
          if (entry.api === 'noreflow') entry.api = 'ok';
          entry.apiMessage = '';
          saveSendLogForCurrentRoom();
          renderSendLog();
        }
        clearTextFailed(text, unique);
      };
      // ① 列表里已经出现服务端确认行 = 已回流，直接算成功
      if (nativeEchoRow(text, at, unique)) { confirm(); return; }
      const ok = await checkSentOnServer(text, at, unique);
      // ② gethistory 里有没有（人多时它只给最近 10 条，可能漏；上面 ① 与引擎/WS 回流兜住）
      if (ok || nativeEchoRow(text, at, unique) || (entry && entry.echoed)) { confirm(); return; }
      if (entry) {
        entry.api = 'noreflow';
        entry.apiMessage = '服务端无记录';
        saveSendLogForCurrentRoom();
        renderSendLog();
      }
      markTextFailed(text, unique);
      showSendFailToast(text, '服务端无记录', { emoticon: !!(unique || (entry && entry.emoticon)) });
      setStatus('未发送成功：' + text, 'err');
    }, SEND_VERIFY_DELAY_MS);
  }

  function clearSendLog() {
    runtime.sendLog.length = 0;
    const rid = resolveSendLogRoomId();
    if (rid) writeStorageRaw(SEND_LOG_KEY_PREFIX + rid, '[]');
    renderSendLog();
    setStatus('当前房间发送记录已清空');
  }

  function formatClock(ts) {
    const d = new Date(ts);
    const now = new Date();
    const sameDay = d.getFullYear() === now.getFullYear() &&
      d.getMonth() === now.getMonth() &&
      d.getDate() === now.getDate();
    const hh = String(d.getHours()).padStart(2, '0');
    const mm = String(d.getMinutes()).padStart(2, '0');
    const ss = String(d.getSeconds()).padStart(2, '0');
    if (sameDay) return hh + ':' + mm + ':' + ss;
    return String(d.getMonth() + 1).padStart(2, '0') + '-' + String(d.getDate()).padStart(2, '0') + ' ' + hh + ':' + mm;
  }

  function formatFullTime(ts) {
    const d = new Date(ts);
    return d.getFullYear() + '-' +
      String(d.getMonth() + 1).padStart(2, '0') + '-' +
      String(d.getDate()).padStart(2, '0') + ' ' +
      String(d.getHours()).padStart(2, '0') + ':' +
      String(d.getMinutes()).padStart(2, '0') + ':' +
      String(d.getSeconds()).padStart(2, '0');
  }

  async function runQueue() {
    if (runtime.sending) return;
    runtime.sending = true;
    try {
      while (runtime.sendQueue.length) {
        const wait = Math.max(0, SEND_MIN_INTERVAL_MS - (Date.now() - runtime.lastSendAt));
        if (wait > 0) await sleep(wait);

        const item = runtime.sendQueue.shift();
        updatePanelMeta();
        const entry = findSendLog(item.logId);
        if (entry) { entry.api = 'pending'; saveSendLogForCurrentRoom(); renderSendLog(); }

        const emoteUnique = (item.extra && (item.extra.emoticonUnique || item.extra.fileId)) || '';
        // 不再自建行，页面自己会插入原生行；这里只等待服务端核对结果
        const confirmItem = runtime.config.sendConfirmEnabled ? { text: item.text, emoticonUnique: emoteUnique, at: Date.now(), logId: item.logId } : null;
        if (confirmItem) {
          runtime.pendingConfirms.push(confirmItem);
          if (runtime.pendingConfirms.length > 20) runtime.pendingConfirms.shift();
        }

        const res = await apiSend(item.text, null, item.extra);
        runtime.lastSendAt = Date.now();

        if (entry) {
          entry.api = res.ok ? 'ok' : 'fail';
          entry.apiMessage = res.ok ? '' : (res.message || String(res.code || ''));
          saveSendLogForCurrentRoom();
          renderSendLog();
        }

        if (res.ok) {
          log('sent ok', item.text);
          // 接口 code 0 只是受理；是否真的发出，以服务端 gethistory 记录与回流为准
          scheduleSendVerify(item.logId, item.text, emoteUnique);
        } else {
          if (confirmItem) {
            const i = runtime.pendingConfirms.indexOf(confirmItem);
            if (i >= 0) runtime.pendingConfirms.splice(i, 1);
          }
          const failMsg = res.message || (res.code != null ? ('code ' + res.code) : '');
          setStatus('发送失败：' + failMsg, 'err');
          markTextFailed(item.text, emoteUnique);
          showSendFailToast(item.text, failMsg, { emoticon: !!(emoteUnique || (item.extra && item.extra.emoticon) || (entry && entry.emoticon)) });
        }
      }
    } catch (error) {
      logError('queue', error);
    } finally {
      runtime.sending = false;
    }
  }

  function parseDanmaku(msg) {
    const info = Array.isArray(msg.info) ? msg.info : null;
    if (!info) return null;
    const user = Array.isArray(info[2]) ? info[2] : [];
    const uid = String(
      (info[0] && info[0][15] && info[0][15].user && info[0][15].user.uid) ||
      user[0] || ''
    );
    let text = String(info[1] || '');
    let emoticonUnique = '';
    let idStr = '';
    let replyMid = '';
    let replyAttr = 0;
    let replyUname = '';
    if (info[0] && info[0][13] && typeof info[0][13] === 'object' && info[0][13].emoticon_unique) {
      emoticonUnique = String(info[0][13].emoticon_unique);
    }
    if (info[0] && info[0][15] && info[0][15].extra) {
      try {
        const extra = JSON.parse(info[0][15].extra || '{}');
        if (!text && extra.content) text = extra.content;
        if (!emoticonUnique && extra.emoticon_unique) emoticonUnique = String(extra.emoticon_unique);
        if (extra.id_str) idStr = String(extra.id_str);
        if (extra.reply_mid && String(extra.reply_mid) !== '0') {
          replyMid = String(extra.reply_mid);
          replyAttr = extra.reply_is_mystery ? 1 : 0;
          replyUname = String(extra.reply_uname || '');
        }
      } catch (error) { /* ignore */ }
    }
    return {
      text: normalizeText(text),
      uname: String(user[1] || ''),
      uid: uid,
      emoticonUnique: emoticonUnique,
      idStr: idStr,
      replyMid: replyMid,
      replyAttr: replyAttr,
      replyUname: replyUname,
      key: String(msg.dm_v2 || idStr || (info[0] && info[0][7]) || (uid + ':' + (emoticonUnique || text)))
    };
  }

  function confirmOwnDanmaku(ev) {
    if (!ev || !runtime.myUid) return;
    const evUid = String(ev.uid || '').trim();
    const evUnique = ev.emoticonUnique ? String(ev.emoticonUnique) : '';
    if (evUid !== String(runtime.myUid)) return;

    // 自己的弹幕收到回流（支持文字与表情唯一标识，仅匹配最近 60 秒记录）：标记发送记录已确认，并撤掉误判划线
    const hit = runtime.sendLog.find((e) => {
      if (e.echoed || e.api === 'fail') return false;
      if (Date.now() - e.at >= 60000) return false;
      if (evUnique && e.emoticon && e.fileId && e.fileId === evUnique) return true;
      return !e.emoticon && e.text === ev.text;
    });
    if (hit) {
      hit.echoed = true;
      hit.echoedAt = Date.now();
      if (hit.api === 'noreflow') hit.api = 'ok';
      if (hit.apiMessage) hit.apiMessage = '';
      saveSendLogForCurrentRoom();
      renderSendLog();
      notifyBatchSegmentConfirmed(hit.id, ev.text);
    } else if (ev.text) {
      notifyBatchSegmentConfirmed(0, ev.text);
    }
    clearTextFailed(ev.text, evUnique);

    if (!runtime.config.sendConfirmEnabled) return;
    const idx = runtime.pendingConfirms.findIndex((p) => (evUnique && p.emoticonUnique === evUnique) || p.text === ev.text);
    if (idx >= 0) {
      runtime.pendingConfirms.splice(idx, 1);
      setStatus('发送成功：' + (ev.text || '表情'), 'ok');
    }
  }

  async function copyText(text) {
    try { await navigator.clipboard.writeText(text); return true; }
    catch (error) {
      try {
        const ta = document.createElement('textarea');
        ta.value = text;
        ta.style.position = 'fixed';
        ta.style.opacity = '0';
        document.body.appendChild(ta);
        ta.select();
        const ok = document.execCommand('copy');
        ta.remove();
        return ok;
      } catch (error2) { return false; }
    }
  }

  // ---------------------------------------------------------------- 弹幕输入框定位与回填
  const DANMAKU_INPUT_SELECTOR = [
    '#fullscreen-danmaku-vm input',
    '#fullscreen-danmaku-vm textarea',
    '.fullscreen-danmaku input',
    '.fullscreen-danmaku textarea',
    '.bilibili-live-player-video-controller input',
    '.bilibili-live-player-video-controller textarea',
    '.web-player-controller-wrap input',
    '.web-player-controller-wrap textarea',
    '#chat-control-panel-vm textarea.chat-input',
    '#chat-control-panel-vm input.chat-input',
    'textarea.chat-input',
    'input.chat-input',
    'input[placeholder*="弹幕"]',
    'textarea[placeholder*="弹幕"]',
    'input[placeholder*="发个"]',
    'textarea[placeholder*="发个"]'
  ].join(',');

  function accessibleDocs() {
    const docs = [];
    const seen = new Set();
    const visit = (doc, depth) => {
      if (!doc || seen.has(doc) || depth > 2) return;
      seen.add(doc);
      docs.push(doc);
      let frames = [];
      try { frames = Array.prototype.slice.call(doc.querySelectorAll('iframe')); } catch (error) { frames = []; }
      for (let i = 0; i < frames.length; i += 1) {
        try {
          const cd = frames[i].contentDocument;
          if (cd) visit(cd, depth + 1);
        } catch (error) { /* 跨域跳过 */ }
      }
    };
    visit(safeTopDoc(), 0);
    if (!seen.has(document)) visit(document, 0);
    return docs;
  }

  function isOwnUiElement(el) {
    if (!el) return false;
    try {
      const root = el.getRootNode ? el.getRootNode() : null;
      if (root && root.host && (root.host.id === 'blex-panel-root' || root.host.id === 'blex-toast-host' || root.host.id === 'blex-meme-picker-host' || root.host.id === 'blex-sc-popover-host')) return true;
      if (el.closest && el.closest('#blex-panel-root, #blex-toast-host, #blex-meme-picker-host, #blex-sc-popover-host, .blex-sidebar-btn, .blex-sc-dock-btn, .blex-meme-picker-btn')) return true;
    } catch (error) { /* ignore */ }
    return false;
  }

  function isDanmakuInputElement(el) {
    if (!el || el.nodeType !== 1 || !el.isConnected) return false;
    if (isOwnUiElement(el)) return false;
    const tag = (el.tagName || '').toUpperCase();
    const isEditable = tag === 'TEXTAREA' ||
      (tag === 'INPUT' && (!el.type || el.type === 'text' || el.type === 'search')) ||
      el.isContentEditable === true;
    if (!isEditable) return false;
    if (el.disabled || el.readOnly) return false;

    const ph = String(el.getAttribute('placeholder') || '');
    const cls = String(el.className || '');
    const idName = String((el.id || '') + ' ' + (el.name || ''));
    if (/弹幕|发个/.test(ph)) return true;
    if (/chat-input|danmaku|danmu|dm-input/i.test(cls) || /chat-input|danmaku|danmu/i.test(idName)) return true;
    if (el.closest && el.closest('#chat-control-panel-vm, #fullscreen-danmaku-vm, .fullscreen-danmaku, .bilibili-live-player-video-controller, .web-player-controller-wrap, [class*="danmaku-input"], [class*="chat-input"]')) {
      return true;
    }
    return false;
  }

  function docOffsetToTarget(srcDoc, targetDoc) {
    if (!srcDoc || !targetDoc || srcDoc === targetDoc) return { x: 0, y: 0 };
    try {
      let x = 0;
      let y = 0;
      let win = srcDoc.defaultView;
      for (let hop = 0; hop < 4 && win; hop += 1) {
        if (win.document === targetDoc) return { x, y };
        const frameEl = win.frameElement;
        if (!frameEl) break;
        const r = frameEl.getBoundingClientRect();
        x += r.left + (frameEl.clientLeft || 0);
        y += r.top + (frameEl.clientTop || 0);
        win = win.parent;
      }
    } catch (error) { /* ignore */ }
    // targetDoc 在 srcDoc 子 iframe 内部（如 iframe 内元素进入原生全屏）
    try {
      let rx = 0;
      let ry = 0;
      let win = targetDoc.defaultView;
      for (let hop = 0; hop < 4 && win; hop += 1) {
        if (win.document === srcDoc) return { x: -rx, y: -ry };
        const frameEl = win.frameElement;
        if (!frameEl) break;
        const r = frameEl.getBoundingClientRect();
        rx += r.left + (frameEl.clientLeft || 0);
        ry += r.top + (frameEl.clientTop || 0);
        win = win.parent;
      }
    } catch (error) { /* ignore */ }
    return { x: 0, y: 0 };
  }

  function getRectInDoc(el, targetDoc) {
    if (!el || !el.getBoundingClientRect) return null;
    try {
      const r = el.getBoundingClientRect();
      const off = docOffsetToTarget(el.ownerDocument || document, targetDoc || safeTopDoc());
      return {
        left: r.left + off.x,
        right: r.right + off.x,
        top: r.top + off.y,
        bottom: r.bottom + off.y,
        width: r.width,
        height: r.height
      };
    } catch (error) { return null; }
  }

  function isElementVisibleInDoc(el, targetDoc) {
    if (!el || !el.isConnected) return false;
    const doc = el.ownerDocument || document;
    const view = doc.defaultView || window;
    const tDoc = targetDoc || safeTopDoc();
    const tView = tDoc.defaultView || window;
    const vw = tDoc.documentElement.clientWidth || tView.innerWidth || 1280;
    const vh = tDoc.documentElement.clientHeight || tView.innerHeight || 720;
    const rect = getRectInDoc(el, tDoc);
    if (!rect || rect.width < 36 || rect.height < 14) return false;
    if (rect.right <= 0 || rect.left >= vw || rect.bottom <= 0 || rect.top >= vh) return false;

    let cur = el;
    let depth = 0;
    while (cur && cur.nodeType === 1 && depth < 8) {
      depth += 1;
      try {
        const cs = view.getComputedStyle(cur);
        if (!cs || cs.display === 'none' || cs.visibility === 'hidden' || Number(cs.opacity) <= 0.05) return false;
      } catch (error) { /* ignore */ }
      cur = cur.parentElement;
    }
    return true;
  }

  function getDanmakuAnchorElement(input) {
    if (!input || !input.getBoundingClientRect) return input;
    const base = input.getBoundingClientRect();
    if (!(base.width > 0 && base.height > 0)) return input;
    const doc = input.ownerDocument || document;
    const view = doc.defaultView || window;
    const vw = doc.documentElement.clientWidth || view.innerWidth || 1280;
    const inSidebar = !!(input.closest && input.closest('#chat-control-panel-vm, #aside-area-vm, .chat-input-ctnr'));

    let anchor = input;
    let cur = input.parentElement;
    let depth = 0;
    while (cur && cur !== doc.body && cur !== doc.documentElement && depth < 6) {
      depth += 1;
      const r = cur.getBoundingClientRect();
      if (!(r.width > 0 && r.height > 0)) break;
      const leftDiff = base.left - r.left;
      const rightDiff = r.right - base.right;
      if (inSidebar) {
        if (leftDiff >= -2 && leftDiff <= 64 && rightDiff >= -2 && rightDiff <= 96 && r.height <= 140 && r.width <= Math.max(base.width + 150, 380)) {
          anchor = cur;
        }
        if (cur.id === 'chat-control-panel-vm' || cur.classList.contains('chat-input-ctnr')) break;
      } else {
        // 网页全屏 / 全屏底部栏：向上包到白色圆角输入胶囊，遇到跨整行底栏容器立即停止
        const fitsPill = leftDiff >= -2 && leftDiff <= 100 &&
          rightDiff >= -2 && rightDiff <= 120 &&
          r.height <= Math.max(base.height + 34, 72) &&
          r.width <= Math.min(vw * 0.52, Math.max(base.width + 190, 480));
        if (fitsPill) anchor = cur;
        else break;
      }
      cur = cur.parentElement;
    }
    return anchor;
  }

  function collectDanmakuInputs() {
    const out = [];
    const seen = new Set();
    const push = (el) => {
      if (!el || seen.has(el)) return;
      if (!isDanmakuInputElement(el)) return;
      seen.add(el);
      out.push(el);
    };

    if (runtime.lastFocusedInput) push(runtime.lastFocusedInput);

    const docs = accessibleDocs();
    for (let i = 0; i < docs.length; i += 1) {
      const doc = docs[i];
      try {
        if (doc.activeElement) push(doc.activeElement);
        const list = doc.querySelectorAll(DANMAKU_INPUT_SELECTOR);
        for (let j = 0; j < list.length; j += 1) push(list[j]);
        // 兼容播放器开放 Shadow DOM 中的底部弹幕输入框
        const hosts = doc.querySelectorAll('#live-player, .live-player-mounter, bili-live-player, [class*="live-player"]');
        for (let k = 0; k < hosts.length; k += 1) {
          const sr = hosts[k] && hosts[k].shadowRoot;
          if (!sr) continue;
          const inner = sr.querySelectorAll(DANMAKU_INPUT_SELECTOR);
          for (let m = 0; m < inner.length; m += 1) push(inner[m]);
        }
      } catch (error) { /* ignore */ }
    }
    return out;
  }

  function isFullscreenLike() {
    const topDoc = safeTopDoc();
    if (topDoc.fullscreenElement || document.fullscreenElement) return true;
    return isWebFullscreen();
  }

  function findBestDanmakuInput(targetDoc) {
    const tDoc = targetDoc || safeTopDoc();
    const candidates = collectDanmakuInputs();
    if (!candidates.length) return null;

    const fullMode = isFullscreenLike();
    let best = null;
    let bestScore = -Infinity;

    for (let i = 0; i < candidates.length; i += 1) {
      const el = candidates[i];
      const doc = el.ownerDocument || document;
      const visible = isElementVisibleInDoc(el, tDoc);
      const inSidebar = !!(el.closest && el.closest('#chat-control-panel-vm, #aside-area-vm, .chat-input-ctnr'));
      const isFocused = doc.activeElement === el || runtime.lastFocusedInput === el;
      const ph = String(el.getAttribute('placeholder') || '');

      let score = 0;
      if (visible) score += 1000;
      if (isFocused) score += 320;
      if (fullMode && !inSidebar) score += 220;
      else if (!fullMode && inSidebar) score += 140;
      else if (!inSidebar) score += 120;
      if (/发个弹幕/.test(ph)) score += 60;
      else if (/弹幕/.test(ph)) score += 30;

      if (score > bestScore) {
        bestScore = score;
        best = { input: el, visible: visible, inSidebar: inSidebar };
      }
    }
    return best;
  }

  function captureDanmakuAnchor(targetDoc) {
    bindFocusOnAccessibleDocs();
    const tDoc = targetDoc || safeTopDoc();
    const best = findBestDanmakuInput(tDoc);
    if (!best || !best.visible) return null;
    const anchorEl = getDanmakuAnchorElement(best.input);
    const rect = getRectInDoc(anchorEl, tDoc);
    if (!rect || rect.width < 36 || rect.height < 14) return null;

    const tView = tDoc.defaultView || window;
    const vw = tDoc.documentElement.clientWidth || tView.innerWidth || 1280;
    const vh = tDoc.documentElement.clientHeight || tView.innerHeight || 720;
    const snapshot = {
      left: rect.left,
      right: rect.right,
      top: rect.top,
      bottom: rect.bottom,
      width: rect.width,
      height: rect.height,
      vw: vw,
      vh: vh,
      fullMode: isFullscreenLike(),
      doc: tDoc,
      at: Date.now()
    };
    runtime.toastAnchorCache = snapshot;
    return snapshot;
  }

  function notifyCaptureDanmakuAnchor() {
    if (!isTopFrame()) {
      const b = topBridge();
      if (b && b.captureDanmakuAnchor) {
        try { b.captureDanmakuAnchor(); return; } catch (error) { /* fallback */ }
      }
    }
    captureDanmakuAnchor();
  }

  const boundFocusDocs = new WeakSet();

  function bindFocusOnAccessibleDocs() {
    if (!isTopFrame()) return;
    const docs = accessibleDocs();
    for (let i = 0; i < docs.length; i += 1) {
      const doc = docs[i];
      if (!doc || boundFocusDocs.has(doc)) continue;
      boundFocusDocs.add(doc);
      doc.addEventListener('focusin', (event) => {
        const target = event.target;
        if (!isDanmakuInputElement(target)) return;
        runtime.lastFocusedInput = target;
        try {
          const p = target.closest && target.closest('#chat-control-panel-vm');
          const liveVm = (p && (p.__vue__ || (p.wrappedJSObject && p.wrappedJSObject.__vue__))) || null;
          enhanceDanmakuInputElement(target, liveVm);
        } catch (error) { /* ignore */ }
        captureDanmakuAnchor();
      }, true);
    }
  }

  function installInputFocusTracker() {
    if (!isTopFrame()) return;
    bindFocusOnAccessibleDocs();
    setTimeout(bindFocusOnAccessibleDocs, 1500);
    setTimeout(bindFocusOnAccessibleDocs, 4000);
  }

  function fillChatInput(text) {
    const clean = normalizeText(text);
    if (!clean) return { ok: false, reason: '内容为空' };
    const best = findBestDanmakuInput(safeTopDoc());
    const input = best && best.input;
    if (!input) {
      setStatus('未找到弹幕输入框', 'warn');
      return { ok: false, reason: '未找到弹幕输入框' };
    }

    try {
      const view = (input.ownerDocument && input.ownerDocument.defaultView) || window;
      input.focus();
      let applied = clean;
      let truncated = false;
      const maxLen = typeof input.maxLength === 'number' && input.maxLength > 0 ? input.maxLength : 0;
      if (maxLen > 0 && applied.length > maxLen) {
        applied = applied.slice(0, maxLen);
        truncated = true;
      }

      if (input.isContentEditable && input.tagName !== 'INPUT' && input.tagName !== 'TEXTAREA') {
        input.textContent = applied;
      } else {
        const desc = Object.getOwnPropertyDescriptor(Object.getPrototypeOf(input), 'value');
        if (desc && desc.set) desc.set.call(input, applied);
        else input.value = applied;
      }

      try {
        const InputEv = view.InputEvent || InputEvent;
        input.dispatchEvent(new InputEv('input', { bubbles: true, cancelable: true, data: applied, inputType: 'insertText' }));
      } catch (error) {
        const Ev = view.Event || Event;
        input.dispatchEvent(new Ev('input', { bubbles: true }));
      }
      try {
        const Ev = view.Event || Event;
        input.dispatchEvent(new Ev('change', { bubbles: true }));
      } catch (error) { /* ignore */ }

      try {
        if (typeof input.setSelectionRange === 'function') {
          const len = String(input.value || '').length;
          input.setSelectionRange(len, len);
        }
      } catch (error) { /* ignore */ }

      runtime.lastFocusedInput = input;
      captureDanmakuAnchor();
      const ctrl = runtime.inputEnhancers.get(input);
      if (ctrl && typeof ctrl.refresh === 'function') ctrl.refresh();
      return { ok: true, text: applied, truncated: truncated, maxLength: maxLen };
    } catch (error) {
      logError('fillChatInput', error);
      return { ok: false, reason: '写入输入框失败' };
    }
  }

  const EMOTE_FAIL_REASON_RE = /表情发送失败|未拥有.*表情|表情.*不可用|无权.*表情|表情.*权限|表情包|emoticon/i;
  function isEmoticonFail(text, reason, isEmoticon) {
    if (isEmoticon) return true;
    const r = String(reason || '').trim();
    if (r && EMOTE_FAIL_REASON_RE.test(r)) return true;
    return false;
  }

  // ---------------------------------------------------------------- 超长弹幕单位计数、智能分段与输入框增强
  // 与 B 站前端模块 76474 / 10162 保持一致：ASCII 32–126 计 1 单位，其余按 2 * char.length 计（中文 2，代理对 Emoji 4）
  function charDanmakuUnits(ch) {
    if (!ch) return 0;
    const cp = ch.codePointAt(0);
    if (cp >= 32 && cp <= 126) return 1;
    return 2 * ch.length;
  }

  function danmakuUnits(str) {
    let total = 0;
    for (const ch of String(str || '')) {
      total += charDanmakuUnits(ch);
    }
    return total;
  }

  function truncateToDanmakuUnits(str, maxUnits) {
    const limit = Math.max(2, Number(maxUnits) || DEFAULT_ROOM_DANMU_UNIT_LIMIT);
    let used = 0;
    let out = '';
    for (const ch of String(str || '')) {
      const w = charDanmakuUnits(ch);
      if (used + w > limit) break;
      used += w;
      out += ch;
    }
    return out.trim();
  }

  function getRoomDanmakuUnitLimit(vm) {
    try {
      const store = vm && vm.$store;
      const fromVm = store && store.getters && store.getters.baseInfoUser && Number(store.getters.baseInfoUser.danmakuLengthLimit);
      if (Number.isFinite(fromVm) && fromVm >= 20) {
        runtime.roomDanmuUnitLimit = Math.round(fromVm);
        return runtime.roomDanmuUnitLimit;
      }
    } catch (error) { /* ignore */ }
    if (runtime.roomDanmuUnitLimit >= 20) return runtime.roomDanmuUnitLimit;
    try {
      const docs = accessibleDocs();
      for (let i = 0; i < docs.length; i += 1) {
        const panel = docs[i].querySelector('#chat-control-panel-vm');
        const v = panel && panel.__vue__;
        const lim = v && v.$store && v.$store.getters && v.$store.getters.baseInfoUser && Number(v.$store.getters.baseInfoUser.danmakuLengthLimit);
        if (Number.isFinite(lim) && lim >= 20) {
          runtime.roomDanmuUnitLimit = Math.round(lim);
          return runtime.roomDanmuUnitLimit;
        }
      }
    } catch (error) { /* ignore */ }
    return DEFAULT_ROOM_DANMU_UNIT_LIMIT;
  }

  async function fetchRoomDanmuUnitLimit() {
    if (!isTopFrame()) return;
    const roomId = await getVerifiedRoomId();
    if (!roomId) return;
    if (runtime.roomDanmuLimitRoomId === roomId && runtime.roomDanmuUnitLimit >= 20) return;
    runtime.roomDanmuLimitRoomId = roomId;
    try {
      const resp = await fetch('https://api.live.bilibili.com/xlive/web-room/v1/index/getInfoByUser?room_id=' + encodeURIComponent(roomId), { credentials: 'include' });
      const data = await resp.json();
      const len = Number(data && data.data && data.data.property && data.data.property.danmu && data.data.property.danmu.length);
      if (Number.isFinite(len) && len >= 20) {
        runtime.roomDanmuUnitLimit = Math.round(len);
        refreshAllInputEnhancers();
      }
    } catch (error) { /* ignore */ }
  }

  const SPLIT_STRONG_BREAK_RE = /[。！？!?；;…]/;
  const SPLIT_SOFT_BREAK_RE = /[，,、：:）)】」』》\])]/;

  function splitDanmakuSegments(rawText, limitUnits, atPrefix) {
    const src = String(rawText == null ? '' : rawText);
    const limit = Math.max(20, Number(limitUnits) || getRoomDanmakuUnitLimit());
    const prefix = (atPrefix && src.startsWith(atPrefix)) ? String(atPrefix) : '';
    const bodyStart = prefix.length;
    const segments = [];

    // 先按换行拆为自然段落，保留原始字符区间用于输入框底层高亮
    let pos = bodyStart;
    while (pos <= src.length) {
      let nl = src.indexOf('\n', pos);
      const lineEnd = nl === -1 ? src.length : nl;
      let segCursor = pos;
      let segLimitEnd = lineEnd;
      if (segLimitEnd > segCursor && src.charAt(segLimitEnd - 1) === '\r') segLimitEnd -= 1;

      while (segCursor < segLimitEnd) {
        // 跳过段首空白
        while (segCursor < segLimitEnd && /[ \t]/.test(src.charAt(segCursor))) segCursor += 1;
        if (segCursor >= segLimitEnd) break;

        // 统计从 segCursor 开始能装入单条上限的最远位置及候选自然断点
        let used = 0;
        let idx = segCursor;
        let hardEnd = segCursor;
        let strongBreak = -1;
        let softBreak = -1;
        let spaceBreak = -1;
        const minNaturalUnits = Math.floor(limit * 0.45);

        while (idx < segLimitEnd) {
          const cp = src.codePointAt(idx);
          const ch = String.fromCodePoint(cp);
          const w = charDanmakuUnits(ch);
          if (used + w > limit) break;
          used += w;
          idx += ch.length;
          hardEnd = idx;
          if (used >= minNaturalUnits) {
            if (SPLIT_STRONG_BREAK_RE.test(ch)) strongBreak = idx;
            else if (SPLIT_SOFT_BREAK_RE.test(ch)) softBreak = idx;
            else if (ch === ' ' || ch === '\t') spaceBreak = idx;
          }
        }

        let cutEnd = hardEnd;
        if (hardEnd < segLimitEnd) {
          if (strongBreak > segCursor) cutEnd = strongBreak;
          else if (softBreak > segCursor) cutEnd = softBreak;
          else if (spaceBreak > segCursor) cutEnd = spaceBreak;
        }
        if (cutEnd <= segCursor) {
          const cp = src.codePointAt(segCursor);
          cutEnd = segCursor + String.fromCodePoint(cp).length;
        }

        // 去掉段尾多余空格，但保留精确视觉起止区间
        let trimEnd = cutEnd;
        while (trimEnd > segCursor && /[ \t]/.test(src.charAt(trimEnd - 1))) trimEnd -= 1;
        const chunkText = src.slice(segCursor, trimEnd).trim();
        if (chunkText) {
          const isFirst = segments.length === 0;
          segments.push({
            index: segments.length,
            text: chunkText,
            start: isFirst && prefix ? 0 : segCursor,
            end: trimEnd,
            units: danmakuUnits(chunkText),
            isReplyHead: !!(isFirst && prefix)
          });
        }
        segCursor = cutEnd;
      }

      if (nl === -1) break;
      pos = nl + 1;
    }

    return segments;
  }

  function injectInputEnhancerStyle(doc) {
    if (!doc || !doc.head) return;
    let style = doc.getElementById('blex-input-enhancer-style');
    if (!style) {
      style = doc.createElement('style');
      style.id = 'blex-input-enhancer-style';
      doc.head.appendChild(style);
    }
    style.textContent = [
      '.blex-seg-area{position:relative!important}',
      '.blex-seg-area textarea.chat-input{overflow-y:auto!important;overflow-x:hidden!important;overscroll-behavior:contain}',
      '@supports not selector(::-webkit-scrollbar){.blex-seg-area textarea.chat-input{scrollbar-width:thin;scrollbar-color:rgba(148,153,160,.6) transparent}}',
      '.blex-seg-area textarea.chat-input::-webkit-scrollbar{width:5px;height:5px}',
      '.blex-seg-area textarea.chat-input::-webkit-scrollbar-track{background:transparent}',
      '.blex-seg-area textarea.chat-input::-webkit-scrollbar-thumb{background:rgba(148,153,160,.55);border-radius:99px}',
      '.blex-seg-area textarea.chat-input::-webkit-scrollbar-thumb:hover{background:rgba(97,102,109,.82)}',
      '.chat-input-ctnr.chat-input-focus.blex-seg-multiline{padding-top:4px!important}',
      '.chat-input-focus.blex-seg-multiline .blex-seg-area textarea.chat-input{height:54px!important}',
      '.blex-seg-area.blex-seg-has-badge textarea.chat-input,.blex-seg-area.blex-seg-has-badge input{padding-right:44px!important}',
      '.blex-seg-backdrop{position:absolute;inset:0;pointer-events:none;overflow:hidden;z-index:0;border-radius:inherit}',
      '.blex-seg-highlights{box-sizing:border-box;width:100%;min-height:100%;margin:0;color:transparent!important;white-space:pre-wrap;word-wrap:break-word;overflow-wrap:break-word;pointer-events:none;user-select:none}',
      '.blex-seg-m{color:transparent!important;border-radius:3px}',
      '.blex-seg-c0{background:rgba(0,174,236,.16);box-shadow:inset 0 -1.5px 0 rgba(0,174,236,.58)}',
      '.blex-seg-c1{background:rgba(251,114,153,.18);box-shadow:inset 0 -1.5px 0 rgba(251,114,153,.62)}',
      '.blex-seg-c2{background:rgba(18,183,106,.16);box-shadow:inset 0 -1.5px 0 rgba(18,183,106,.58)}',
      '.blex-seg-c3{background:rgba(245,158,11,.18);box-shadow:inset 0 -1.5px 0 rgba(245,158,11,.62)}',
      '.blex-seg-ta-active{position:relative!important;z-index:1!important;background:transparent!important}',
      '.blex-seg-badge{position:absolute;right:8px;bottom:4px;z-index:3;height:18px;padding:0 6px;border-radius:99px;background:rgba(97,102,109,.16);color:#4e5359;font:600 11px/18px -apple-system,BlinkMacSystemFont,"PingFang SC","Microsoft YaHei",sans-serif;font-variant-numeric:tabular-nums;white-space:nowrap;pointer-events:auto;cursor:default;user-select:none;transition:background-color .14s ease,color .14s ease}',
      '.chat-input-focus .blex-seg-area .blex-seg-badge{right:48px;bottom:4px}',
      '.blex-seg-badge.is-multi{background:#00aeec;color:#fff;box-shadow:0 1px 4px rgba(0,174,236,.35)}',
      '.blex-seg-badge[hidden]{display:none!important}',
      '.blex-chat-tool-btns{display:inline-flex;align-items:center;gap:2px;padding-left:6px;flex-shrink:0}',
      '.chat-input-ctnr.chat-input-focus+.blex-chat-tool-btns{flex-direction:column;justify-content:center;gap:6px;padding-left:6px}',
      '.blex-chat-tool-btns+.icon-right-part:not(.is-collapsed){padding-left:4px!important}',
      '.blex-meme-picker-btn{display:inline-flex;align-items:center;justify-content:center;width:24px;height:24px;padding:0;margin:0;border:0;border-radius:6px;background:transparent;color:var(--text2,#61666d);cursor:pointer;flex-shrink:0;transition:background-color .14s ease,color .14s ease}',
      '.icon-right-part>.blex-meme-picker-btn{margin-right:4px}',
      '.blex-meme-picker-btn svg{width:17px;height:17px;display:block;fill:none;stroke:currentColor;stroke-width:1.9;stroke-linecap:round;stroke-linejoin:round}',
      '.blex-meme-picker-btn:hover{background:rgba(0,174,236,.12);color:#00aeec}',
      '.blex-meme-picker-btn.is-open{background:#00aeec;color:#fff}',
      '.blex-sc-anchor-bar{display:flex;justify-content:flex-end;align-items:center;padding:5px 10px 0;pointer-events:none;position:relative;z-index:26}',
      '.blex-sc-anchor-bar.is-fallback{position:absolute;top:0;right:0;left:0;padding:6px 10px 0}',
      '.blex-sc-dock-btn{display:inline-flex;align-items:center;gap:4px;height:22px;padding:0 8px;border:1px solid rgba(42,96,178,.28);border-radius:99px;background:rgba(255,255,255,.92);color:#2a60b2;font:600 11px/1 -apple-system,BlinkMacSystemFont,"PingFang SC","Microsoft YaHei",sans-serif;box-shadow:0 2px 8px rgba(24,25,28,.1);cursor:pointer;pointer-events:auto;user-select:none;transition:background-color .14s ease,border-color .14s ease,color .14s ease,box-shadow .14s ease}',
      '.blex-sc-dock-btn svg{width:13px;height:13px;display:block;fill:none;stroke:currentColor;stroke-width:1.9;stroke-linecap:round;stroke-linejoin:round;flex-shrink:0}',
      '.blex-sc-dock-btn:hover{background:#2a60b2;border-color:#2a60b2;color:#fff;box-shadow:0 3px 10px rgba(42,96,178,.28)}',
      '.blex-sc-dock-btn.is-open{background:#2a60b2;border-color:#2a60b2;color:#fff}',
      '.blex-sc-dock-cnt{font-variant-numeric:tabular-nums;opacity:.92}',
      '.player-full-win .blex-sc-dock-btn{background:rgba(24,25,28,.68);border-color:rgba(255,255,255,.26);color:#f1f5f9}',
      '.player-full-win .blex-sc-dock-btn:hover,.player-full-win .blex-sc-dock-btn.is-open{background:#2a60b2;border-color:#5390e6;color:#fff}'
    ].join('\n');
  }

  function buildHighlightedBackdropHtml(rawText, segments) {
    if (!rawText || !segments || segments.length < 2) return '';
    let html = '';
    let cursor = 0;
    for (let i = 0; i < segments.length; i += 1) {
      const seg = segments[i];
      if (seg.start > cursor) {
        html += escapeHtml(rawText.slice(cursor, seg.start));
      }
      const cls = 'blex-seg-m blex-seg-c' + (i % 4);
      html += '<mark class="' + cls + '">' + escapeHtml(rawText.slice(seg.start, seg.end)) + '</mark>';
      cursor = seg.end;
    }
    if (cursor < rawText.length) {
      html += escapeHtml(rawText.slice(cursor));
    }
    if (rawText.endsWith('\n')) html += '\u200b';
    return html;
  }

  function replaceInputNewlinesWithSpace(text) {
    return String(text == null ? '' : text).replace(/(?:\r\n|\r|\n)+/g, ' ');
  }

  function sanitizeInputElementNewlines(ta, curVm) {
    if (!ta || !ta.isConnected) return false;
    const raw = String(ta.value || '');
    if (!/[\r\n]/.test(raw)) return false;
    const start = typeof ta.selectionStart === 'number' ? ta.selectionStart : raw.length;
    const end = typeof ta.selectionEnd === 'number' ? ta.selectionEnd : start;
    const cleaned = replaceInputNewlinesWithSpace(raw);
    const nextStart = Math.min(cleaned.length, replaceInputNewlinesWithSpace(raw.slice(0, start)).length);
    const nextEnd = Math.min(cleaned.length, replaceInputNewlinesWithSpace(raw.slice(0, end)).length);

    const desc = Object.getOwnPropertyDescriptor(Object.getPrototypeOf(ta), 'value');
    if (desc && desc.set) desc.set.call(ta, cleaned);
    else ta.value = cleaned;

    if (curVm && typeof curVm === 'object' && 'chatInput' in curVm && curVm.chatInput !== cleaned) {
      try { curVm.chatInput = cleaned; } catch (error) { /* ignore */ }
    }
    try {
      if (typeof ta.setSelectionRange === 'function' && ta.ownerDocument && ta.ownerDocument.activeElement === ta) {
        ta.setSelectionRange(nextStart, nextEnd);
      }
    } catch (error) { /* ignore */ }
    return true;
  }

  function insertTextAtInputSelection(ta, text, view, curVm) {
    if (!ta || !ta.isConnected) return;
    const doc = ta.ownerDocument || document;
    const inserted = replaceInputNewlinesWithSpace(text);
    let ok = false;
    try {
      if (typeof doc.execCommand === 'function') {
        ok = !!doc.execCommand('insertText', false, inserted);
      }
    } catch (error) { ok = false; }
    if (!ok) {
      const raw = String(ta.value || '');
      const start = typeof ta.selectionStart === 'number' ? ta.selectionStart : raw.length;
      const end = typeof ta.selectionEnd === 'number' ? ta.selectionEnd : start;
      const nextVal = replaceInputNewlinesWithSpace(raw.slice(0, start) + inserted + raw.slice(end));
      const caret = Math.min(nextVal.length, replaceInputNewlinesWithSpace(raw.slice(0, start) + inserted).length);
      const desc = Object.getOwnPropertyDescriptor(Object.getPrototypeOf(ta), 'value');
      if (desc && desc.set) desc.set.call(ta, nextVal);
      else ta.value = nextVal;
      if (curVm && typeof curVm === 'object' && 'chatInput' in curVm && curVm.chatInput !== nextVal) {
        try { curVm.chatInput = nextVal; } catch (error) { /* ignore */ }
      }
      try {
        if (typeof ta.setSelectionRange === 'function') ta.setSelectionRange(caret, caret);
      } catch (error) { /* ignore */ }
      try {
        const Ev = (view && view.Event) || Event;
        ta.dispatchEvent(new Ev('input', { bubbles: true }));
      } catch (error) { /* ignore */ }
    } else {
      sanitizeInputElementNewlines(ta, curVm);
    }
  }

  function patchChatControlVm(vm) {
    if (!vm || vm.__blexControlPatched) return;
    vm.__blexControlPatched = true;

    // 1. 屏蔽聊天输入框官方 .lr-toast（精准拦截，不影响页面其他区域提示）
    if (typeof vm.showToast === 'function' && !vm.showToast.__blexWrapped) {
      const origShowToast = vm.showToast;
      const wrapped = function () {
        if (runtime.config.blockOfficialChatToast) return;
        return origShowToast.apply(this || vm, arguments);
      };
      wrapped.__blexWrapped = true;
      vm.showToast = wrapped;
    }
    if (typeof vm.showInputLimitToast === 'function' && !vm.showInputLimitToast.__blexWrapped) {
      const origLimitToast = vm.showInputLimitToast;
      const wrapped = function () {
        if (runtime.config.blockOfficialChatToast || runtime.config.longDanmakuSplitEnabled) return;
        return origLimitToast.apply(this || vm, arguments);
      };
      wrapped.__blexWrapped = true;
      vm.showInputLimitToast = wrapped;
    }
    if (typeof vm.linkMsg === 'function' && !vm.linkMsg.__blexWrapped) {
      const origLinkMsg = vm.linkMsg;
      const wrapped = function (anchor) {
        const self = this || vm;
        if (runtime.config.blockOfficialChatToast && self.$refs && anchor === self.$refs.inputLimitAnchor) return;
        return origLinkMsg.apply(self, arguments);
      };
      wrapped.__blexWrapped = true;
      vm.linkMsg = wrapped;
    }

    // 2. 解除 Vue 2 chatInput 字数截断：生产构建中 watcher.expression 为空且 cb 已 bind 为 [native code]，
    //    直接覆写 computed 属性 inputLengthLimit（getRoomDanmakuUnitLimit 仍从 Vuex 读真实上限）即可彻底放开输入长度
    try {
      const limitDesc = Object.getOwnPropertyDescriptor(vm, 'inputLengthLimit') ||
        Object.getOwnPropertyDescriptor(Object.getPrototypeOf(vm), 'inputLengthLimit');
      if (limitDesc && typeof limitDesc.get === 'function' && !limitDesc.get.__blexWrapped) {
        const origGet = limitDesc.get;
        const wrappedGet = function () {
          if (runtime.config.longDanmakuSplitEnabled) return 100000;
          return origGet.call(this || vm);
        };
        wrappedGet.__blexWrapped = true;
        Object.defineProperty(vm, 'inputLengthLimit', {
          configurable: true,
          enumerable: limitDesc.enumerable !== false,
          get: wrappedGet
        });
      }
    } catch (error) { logError('patch inputLengthLimit', error); }

    const wrapWatchHandler = (origFn) => {
      if (typeof origFn !== 'function' || origFn.__blexWrapped) return origFn;
      const wrapped = function (newVal) {
        const self = this || vm;
        if (runtime.config.longDanmakuSplitEnabled) {
          try {
            if (self.atUserName && String(newVal || '').indexOf(self.atUserName) === -1) {
              self.tempAtUserName = '';
            } else if (self.atUserName) {
              self.tempAtUserName = self.atUserName;
            }
          } catch (error) { /* ignore */ }
          return;
        }
        return origFn.apply(self, arguments);
      };
      wrapped.__blexWrapped = true;
      return wrapped;
    };

    if (typeof vm.onWatchChatInput === 'function') {
      vm.onWatchChatInput = wrapWatchHandler(vm.onWatchChatInput);
    }
    if (Array.isArray(vm._watchers)) {
      const watchKeys = vm.$options && vm.$options.watch ? Object.keys(vm.$options.watch) : [];
      const chatWatchPos = watchKeys.indexOf('chatInput');
      const userWatchers = vm._watchers.filter((w) => w && w.user && typeof w.cb === 'function');
      if (chatWatchPos >= 0 && userWatchers[chatWatchPos]) {
        userWatchers[chatWatchPos].cb = wrapWatchHandler(userWatchers[chatWatchPos].cb);
      }
      for (let i = 0; i < vm._watchers.length; i += 1) {
        const w = vm._watchers[i];
        if (!w || typeof w.cb !== 'function') continue;
        const src = String(w.cb || '');
        if (w.expression === 'chatInput' || /showInputLimitToast|inputLengthLimit/.test(src)) {
          w.cb = wrapWatchHandler(w.cb);
        }
      }
    }

    // 3. 拦截超长弹幕或批处理进行中的发送，交由分段串行队列执行
    //    注意：Vue 2 模板 @click="sendDanmaku" 触发时调用 invokeWithErrorHandling(fn, null, args)，
    //    此时 this 为 null，因此必须回退到闭包内的 vm！
    if (typeof vm.sendDanmaku === 'function' && !vm.sendDanmaku.__blexWrapped) {
      const origSend = vm.sendDanmaku;
      const wrapped = function (t, e, n, r, o) {
        const self = (this && typeof this === 'object' && 'chatInput' in this) ? this : vm;
        if (!r && typeof self.chatInput === 'string' && /[\r\n]/.test(self.chatInput)) {
          try { self.chatInput = replaceInputNewlinesWithSpace(self.chatInput); } catch (error) { /* ignore */ }
        }
        try {
          if (!r && tryDispatchSplitFromVm(self)) {
            return Promise.resolve();
          }
        } catch (error) {
          logError('split sendDanmaku', error);
        }
        return origSend.apply(self, arguments);
      };
      wrapped.__blexWrapped = true;
      vm.sendDanmaku = wrapped;
    }
  }

  function tryDispatchSplitFromVm(vm) {
    if (!vm || !runtime.config.longDanmakuSplitEnabled) return false;
    const rawInput = replaceInputNewlinesWithSpace(vm.chatInput || '');
    if (vm.chatInput !== rawInput) {
      try { vm.chatInput = rawInput; } catch (error) { /* ignore */ }
    }
    if (!rawInput.trim()) return false;
    if (!vm.isLogin || vm.isBlockPanelOpen || vm.isUserBlocked || !vm.allowSendingDanmaku) return false;

    const atPrefix = (vm.atUserName && rawInput.indexOf(vm.atUserName) === 0) ? String(vm.atUserName) : '';
    const roomLimit = getRoomDanmakuUnitLimit(vm);
    const segs = splitDanmakuSegments(rawInput, roomLimit, atPrefix);
    const batchActive = isSplitBatchActive();
    if (!(segs.length > 1 || (segs.length === 1 && batchActive))) return false;

    const replyMeta = (atPrefix && vm.atUid) ? {
      replyMid: String(vm.atUid),
      replyAttr: Number(vm.atIsMystery) || 0,
      replayDmid: String(vm.atReplyDmId || ''),
      replyUname: atPrefix.replace(/^@/, '').trim()
    } : null;
    const baseUser = vm.$store && vm.$store.getters && vm.$store.getters.baseInfoUser;
    const userColor = getOfficialDanmakuColor(vm);
    const userMode = (baseUser && Number(baseUser.danmakuMode)) || 1;
    if (typeof vm.clearInput === 'function') vm.clearInput();
    else vm.chatInput = '';
    if (typeof vm.clearAtInfo === 'function') vm.clearAtInfo();
    captureDanmakuAnchor();
    enqueueSplitBatch(segs, { replyMeta: replyMeta, color: userColor, mode: userMode });
    return true;
  }

  function bindSendButtonSplitInterceptor(panel, vm) {
    if (!panel || !panel.isConnected) return;
    const sendBtn = panel.querySelector('.send-btn-wrapper');
    if (!sendBtn || sendBtn.dataset.blexSplitClick === '1') return;
    sendBtn.dataset.blexSplitClick = '1';
    sendBtn.addEventListener('click', (event) => {
      const liveVm = (panel && (panel.__vue__ || (panel.wrappedJSObject && panel.wrappedJSObject.__vue__))) || vm;
      if (!liveVm) return;
      if (typeof liveVm.chatInput === 'string' && /[\r\n]/.test(liveVm.chatInput)) {
        try { liveVm.chatInput = replaceInputNewlinesWithSpace(liveVm.chatInput); } catch (error) { /* ignore */ }
      }
      if (tryDispatchSplitFromVm(liveVm)) {
        event.preventDefault();
        event.stopImmediatePropagation();
      }
    }, true);
  }

  function enhanceDanmakuInputElement(ta, vm) {
    if (!ta || !ta.isConnected || ta.dataset.blexSegEnhanced === '1') return;
    const area = ta.parentElement;
    if (!area) return;
    ta.dataset.blexSegEnhanced = '1';

    const doc = ta.ownerDocument || document;
    const view = doc.defaultView || window;
    injectInputEnhancerStyle(doc);
    area.classList.add('blex-seg-area');

    const backdrop = doc.createElement('div');
    backdrop.className = 'blex-seg-backdrop';
    backdrop.setAttribute('aria-hidden', 'true');
    const highlights = doc.createElement('div');
    highlights.className = 'blex-seg-highlights';
    backdrop.appendChild(highlights);
    area.insertBefore(backdrop, ta);

    const badge = doc.createElement('span');
    badge.className = 'blex-seg-badge';
    badge.hidden = true;
    area.appendChild(badge);

    const origMaxLength = ta.getAttribute('maxlength');

    const syncMetrics = () => {
      try {
        const cs = view.getComputedStyle(ta);
        if (!cs) return;
        const props = [
          'fontFamily', 'fontSize', 'fontWeight', 'fontStyle', 'letterSpacing',
          'lineHeight', 'textIndent', 'wordSpacing', 'tabSize',
          'paddingTop', 'paddingRight', 'paddingBottom', 'paddingLeft',
          'boxSizing'
        ];
        for (let i = 0; i < props.length; i += 1) {
          const p = props[i];
          if (cs[p] != null) highlights.style[p] = cs[p];
        }
        highlights.style.borderWidth = '0px';
        highlights.style.borderStyle = 'none';
        // 使用 clientWidth/clientHeight（排除滚动条与边框），确保滚动条出现时分段高亮不错位
        backdrop.style.left = (ta.offsetLeft + ta.clientLeft) + 'px';
        backdrop.style.top = (ta.offsetTop + ta.clientTop) + 'px';
        backdrop.style.width = ta.clientWidth + 'px';
        backdrop.style.height = ta.clientHeight + 'px';
        backdrop.scrollTop = ta.scrollTop;
        backdrop.scrollLeft = ta.scrollLeft;
      } catch (error) { /* ignore */ }
    };

    const getLiveVm = () => {
      if (vm) return vm;
      const p = ta.closest && ta.closest('#chat-control-panel-vm');
      return p && (p.__vue__ || (p.wrappedJSObject && p.wrappedJSObject.__vue__)) || null;
    };

    let composing = false;

    const refresh = () => {
      if (!ta.isConnected) return;
      const curVm = getLiveVm();
      if (curVm && !curVm.__blexControlPatched) patchChatControlVm(curVm);
      if (!composing) sanitizeInputElementNewlines(ta, curVm);
      const enabled = !!runtime.config.longDanmakuSplitEnabled;
      if (enabled) {
        if (ta.hasAttribute('maxlength')) ta.removeAttribute('maxlength');
      } else if (origMaxLength != null && !ta.hasAttribute('maxlength')) {
        ta.setAttribute('maxlength', origMaxLength);
      }

      const raw = String(ta.value || '');
      const ctnr = ta.closest && ta.closest('.chat-input-ctnr');

      if (!raw.trim()) {
        if (ctnr) ctnr.classList.remove('blex-seg-multiline');
      }

      if (!enabled || !raw.trim()) {
        if (ctnr && raw.trim()) {
          ctnr.classList.toggle('blex-seg-multiline', ta.classList.contains('multi-line') || !!(curVm && curVm.isMultiLine) || ta.scrollHeight > ta.clientHeight);
        }
        highlights.innerHTML = '';
        ta.classList.remove('blex-seg-ta-active');
        area.classList.remove('blex-seg-has-badge');
        badge.hidden = true;
        return;
      }

      const atPrefix = (curVm && curVm.atUserName && raw.indexOf(curVm.atUserName) === 0) ? String(curVm.atUserName) : '';
      const roomLimit = getRoomDanmakuUnitLimit(curVm);
      const segs = splitDanmakuSegments(raw, roomLimit, atPrefix);
      const bodyUnits = danmakuUnits(atPrefix ? raw.slice(atPrefix.length) : raw);
      if (ctnr) {
        const isMultiLine = ta.classList.contains('multi-line') || !!(curVm && curVm.isMultiLine) || segs.length >= 2 || ta.scrollHeight > ta.clientHeight;
        ctnr.classList.toggle('blex-seg-multiline', isMultiLine);
      }

      if (!segs.length) {
        highlights.innerHTML = '';
        ta.classList.remove('blex-seg-ta-active');
        area.classList.remove('blex-seg-has-badge');
        badge.hidden = true;
        return;
      }

      area.classList.add('blex-seg-has-badge');
      badge.hidden = false;
      badge.textContent = segs.length + '段';
      badge.classList.toggle('is-multi', segs.length >= 2);
      badge.title = segs.length >= 2
        ? ('当前 ' + bodyUnits + ' / ' + roomLimit + ' 单位，将自动分为 ' + segs.length + ' 段串行发送')
        : ('当前 ' + bodyUnits + ' / ' + roomLimit + ' 单位（1 段弹幕）');

      if (segs.length >= 2) {
        ta.classList.add('blex-seg-ta-active');
        syncMetrics();
        highlights.innerHTML = buildHighlightedBackdropHtml(raw, segs);
        backdrop.scrollTop = ta.scrollTop;
        backdrop.scrollLeft = ta.scrollLeft;
      } else {
        highlights.innerHTML = '';
        ta.classList.remove('blex-seg-ta-active');
      }
    };

    const syncScroll = () => {
      if (backdrop.clientWidth !== ta.clientWidth || backdrop.clientHeight !== ta.clientHeight) {
        syncMetrics();
      }
      backdrop.scrollTop = ta.scrollTop;
      backdrop.scrollLeft = ta.scrollLeft;
    };

    const scheduleFocusSync = () => {
      refresh();
      setTimeout(syncMetrics, 60);
      setTimeout(syncMetrics, 340);
    };

    badge.addEventListener('wheel', (event) => {
      if (ta.scrollHeight > ta.clientHeight && event.deltaY) {
        ta.scrollTop += event.deltaY;
        syncScroll();
        event.preventDefault();
      }
    }, { passive: false });

    // B 站弹幕不支持回车：粘贴/输入/Shift+Enter 时自动将回车换行符替换为空格
    ta.addEventListener('compositionstart', () => { composing = true; });
    ta.addEventListener('compositionend', () => {
      composing = false;
      sanitizeInputElementNewlines(ta, getLiveVm());
      refresh();
    });
    ta.addEventListener('paste', (event) => {
      try {
        const clip = event.clipboardData && event.clipboardData.getData('text/plain');
        if (clip && /[\r\n]/.test(clip)) {
          event.preventDefault();
          event.stopPropagation();
          insertTextAtInputSelection(ta, replaceInputNewlinesWithSpace(clip), view, getLiveVm());
          refresh();
        }
      } catch (error) { /* ignore */ }
    }, true);
    ta.addEventListener('input', (event) => {
      if (!composing && !(event && event.isComposing)) {
        sanitizeInputElementNewlines(ta, getLiveVm());
      }
      refresh();
    }, true);
    ta.addEventListener('keyup', refresh);
    ta.addEventListener('focus', scheduleFocusSync);
    ta.addEventListener('blur', scheduleFocusSync);
    ta.addEventListener('scroll', syncScroll, { passive: true });
    ta.addEventListener('keydown', (event) => {
      if (event.key === 'Enter' && event.shiftKey && !event.isComposing) {
        event.preventDefault();
        event.stopPropagation();
        insertTextAtInputSelection(ta, ' ', view, getLiveVm());
        refresh();
        return;
      }
      if (event.key === 'Enter' && !event.shiftKey && !event.isComposing) {
        sanitizeInputElementNewlines(ta, getLiveVm());
      }
      // 兜底：若存在未挂 Vue sendDanmaku 的独立输入框（如旧全屏栏），同样支持超长分段发送
      if (event.key === 'Enter' && !event.shiftKey && !event.isComposing && (!vm || !vm.__blexControlPatched)) {
        const raw = replaceInputNewlinesWithSpace(ta.value || '');
        if (!raw.trim()) return;
        if (runtime.config.longDanmakuSplitEnabled) {
          const segs = splitDanmakuSegments(raw, getRoomDanmakuUnitLimit(vm), '');
          if (segs.length > 1 || (segs.length === 1 && isSplitBatchActive())) {
            event.preventDefault();
            event.stopPropagation();
            const desc = Object.getOwnPropertyDescriptor(Object.getPrototypeOf(ta), 'value');
            if (desc && desc.set) desc.set.call(ta, '');
            else ta.value = '';
            try { ta.dispatchEvent(new (view.Event || Event)('input', { bubbles: true })); } catch (error) { /* ignore */ }
            captureDanmakuAnchor();
            enqueueSplitBatch(segs, { replyMeta: null, color: getOfficialDanmakuColor(vm), mode: 1 });
            refresh();
          }
        }
      }
    }, true);

    if (typeof view.ResizeObserver === 'function') {
      try {
        const ro = new view.ResizeObserver(() => {
          syncMetrics();
          refresh();
        });
        ro.observe(ta);
      } catch (error) { /* ignore */ }
    }

    if (vm && typeof vm.$watch === 'function') {
      try {
        vm.$watch('chatInput', (val) => {
          if (!composing && typeof val === 'string' && /[\r\n]/.test(val)) {
            try { vm.chatInput = replaceInputNewlinesWithSpace(val); } catch (error) { /* ignore */ }
          }
          if (typeof vm.$nextTick === 'function') vm.$nextTick(refresh);
          else requestAnimationFrame(refresh);
        });
      } catch (error) { /* ignore */ }
    }

    runtime.inputEnhancers.set(ta, { refresh: refresh, syncMetrics: syncMetrics });
    refresh();
  }

  function applyAtTarget(vm, panel, target) {
    const targetVm = vm || (panel && (panel.__vue__ || (panel.wrappedJSObject && panel.wrappedJSObject.__vue__))) || null;
    if (!targetVm) {
      setStatus('未找到弹幕输入组件，请稍后再试', 'warn');
      return false;
    }
    const uid = String(target && target.uid || '').trim();
    const uname = normalizeText(target && (target.uname || target.username) || '');
    if (!uid || !uname) {
      setStatus('未获取到有效的 @ 对象信息', 'warn');
      return false;
    }

    const prefix = '@' + uname + ' ';
    let existing = String(targetVm.chatInput || '');
    if (targetVm.atUserName && existing.startsWith(targetVm.atUserName)) {
      existing = existing.slice(targetVm.atUserName.length);
    } else if (existing.startsWith(prefix)) {
      existing = existing.slice(prefix.length);
    } else if (existing.startsWith('@' + uname)) {
      existing = existing.slice(('@' + uname).length).replace(/^\s+/, '');
    }

    targetVm.isSMatchInput = false;
    targetVm.anyPlayerIsHighLighted = false;
    targetVm.highlightedPlayerName = null;
    targetVm.atUserName = prefix;
    targetVm.tempAtUserName = prefix;
    targetVm.atUid = Number(uid);
    targetVm.atIsMystery = Boolean(target && target.isMystery);
    targetVm.atReplyDmId = '';
    targetVm.chatInput = prefix + existing;

    if (typeof targetVm.focusInput === 'function') {
      try { targetVm.focusInput(); } catch (error) { /* ignore */ }
    }
    if (typeof targetVm.deleteAtUser === 'function' && !targetVm.__blexAtDeleteBound) {
      targetVm.__blexAtDeleteBound = true;
      try { targetVm.deleteAtUser(); } catch (error) { /* ignore */ }
    }

    const focusTa = () => {
      const ta = (panel && panel.querySelector('textarea.chat-input')) ||
        (targetVm.$refs && targetVm.$refs.danmuInput) || null;
      if (ta) {
        try {
          ta.focus();
          const len = String(ta.value || '').length;
          if (typeof ta.setSelectionRange === 'function') ta.setSelectionRange(len, len);
        } catch (error) { /* ignore */ }
        const ctrl = runtime.inputEnhancers.get(ta);
        if (ctrl && typeof ctrl.refresh === 'function') ctrl.refresh();
      }
    };
    if (typeof targetVm.$nextTick === 'function') targetVm.$nextTick(focusTa);
    else requestAnimationFrame(focusTa);

    runtime.uidNameCache.set(uid, uname);
    setStatus('已 @' + uname + '（UID ' + uid + '）', 'ok');
    return true;
  }

  function ensureChatToolBtnGroup(panel) {
    if (!panel || !panel.isConnected) return null;
    const existing = panel.querySelector('.blex-chat-tool-btns');
    if (existing && existing.isConnected) return existing;
    const doc = panel.ownerDocument || document;
    const mainRow = panel.querySelector('.chat-main-row');
    const inputCtnr = mainRow && mainRow.querySelector('.chat-input-ctnr');
    const rightPart = mainRow && mainRow.querySelector('.icon-right-part');
    if (!mainRow) return panel.querySelector('.icon-right-part');

    const group = doc.createElement('div');
    group.className = 'blex-chat-tool-btns';
    if (inputCtnr && inputCtnr.parentNode === mainRow) {
      mainRow.insertBefore(group, inputCtnr.nextSibling);
    } else if (rightPart && rightPart.parentNode === mainRow) {
      mainRow.insertBefore(group, rightPart);
    } else {
      mainRow.appendChild(group);
    }
    return group;
  }

  // ---------------------------------------------------------------- sb6657 烂梗浮卡（随机 / 搜索）
  function requestSb6657Json(opts) {
    return new Promise((resolve, reject) => {
      const gmReq = typeof GM_xmlhttpRequest === 'function'
        ? GM_xmlhttpRequest
        : (typeof GM !== 'undefined' && GM && typeof GM.xmlHttpRequest === 'function' ? GM.xmlHttpRequest.bind(GM) : null);
      if (!gmReq) {
        reject(new Error('当前脚本管理器未授予 GM_xmlhttpRequest 权限'));
        return;
      }

      const method = String((opts && opts.method) || 'GET').toUpperCase();
      const headers = { [SB6657_PLUGIN_HEADER_KEY]: SB6657_PLUGIN_HEADER_VAL };
      if (method === 'POST') headers['Content-Type'] = 'application/json';
      const timeoutMs = (opts && opts.timeoutMs) || SB6657_REQUEST_TIMEOUT_MS;

      try {
        const reqOpts = {
          method: method,
          url: opts.url,
          headers: headers,
          timeout: timeoutMs,
          onload: (resp) => {
            const status = Number(resp && resp.status) || 0;
            const rawText = String((resp && resp.responseText) || '');
            let data = null;
            try { data = rawText ? JSON.parse(rawText) : null; } catch (error) { data = null; }

            if (status === 4000) {
              reject(new Error('操作太快，请稍后再试'));
              return;
            }
            if (status === 403 && data && data.needTurnstile) {
              reject(new Error('触发安全校验，请先访问 sb6657.cn 完成验证后再试'));
              return;
            }
            if (status < 200 || status >= 300) {
              const msg = (data && (data.msg || data.message)) || rawText.trim().slice(0, 120) || ('HTTP ' + status);
              reject(new Error('HTTP ' + status + '：' + msg));
              return;
            }
            if (!data || typeof data !== 'object') {
              reject(new Error('烂梗接口未返回有效 JSON'));
              return;
            }
            if (data.code !== 200 && data.code !== '200') {
              reject(new Error((data.msg || data.message || ('接口返回异常（code ' + data.code + '）'))));
              return;
            }
            resolve(data.data);
          },
          onerror: (resp) => {
            const detail = (resp && (resp.error || resp.statusText)) || '网络请求失败（请检查网络或油猴 @connect 授权）';
            reject(new Error(String(detail)));
          },
          ontimeout: () => {
            reject(new Error('烂梗接口请求超时，请重试'));
          },
          onabort: () => {
            reject(new Error('请求已中止'));
          }
        };
        if (method !== 'GET' && method !== 'HEAD' && opts.body !== undefined) {
          reqOpts.data = typeof opts.body === 'string' ? opts.body : JSON.stringify(opts.body);
        }
        gmReq(reqOpts);
      } catch (error) {
        reject(error);
      }
    });
  }

  async function fetchSb6657RandomMeme() {
    const data = await requestSb6657Json({ method: 'GET', url: SB6657_API_RAND_URL });
    const barrage = normalizeText(data && data.barrage);
    if (!barrage) throw new Error('未获取到有效烂梗内容');
    return {
      id: data && data.id != null ? String(data.id) : '',
      barrage: barrage
    };
  }

  async function searchSb6657Memes(keyword, pageNum) {
    const q = normalizeText(keyword);
    const page = Math.max(1, Number(pageNum) || 1);
    const data = await requestSb6657Json({
      method: 'POST',
      url: SB6657_API_SEARCH_URL,
      body: {
        D: '油猴',
        barrage: q,
        pageNum: page,
        pageSize: SB6657_SEARCH_PAGE_SIZE,
        sort: 0
      }
    });
    const rawList = Array.isArray(data) ? data : (Array.isArray(data && data.list) ? data.list : []);
    const list = [];
    for (let i = 0; i < rawList.length; i += 1) {
      const item = rawList[i];
      const barrage = normalizeText(item && item.barrage);
      if (!barrage) continue;
      list.push({
        id: item && item.id != null ? String(item.id) : '',
        barrage: barrage
      });
    }
    const total = Array.isArray(data) ? list.length : (Number(data && data.total) || 0);
    const explicitLast = (data && typeof data.lastPage === 'boolean')
      ? data.lastPage
      : (data && typeof data.isLastPage === 'boolean' ? data.isLastPage : null);
    const isLastPage = explicitLast !== null ? explicitLast : rawList.length < SB6657_SEARCH_PAGE_SIZE;
    return { list: list, total: total, isLastPage: isLastPage };
  }

  async function dispatchMemeDanmaku(rawText, vm) {
    const clean = normalizeText(rawText);
    if (!clean) return false;
    const roomLimit = getRoomDanmakuUnitLimit(vm);
    if (runtime.config.longDanmakuSplitEnabled) {
      const segs = splitDanmakuSegments(clean, roomLimit, '');
      if (segs.length > 1 || (segs.length === 1 && isSplitBatchActive())) {
        captureDanmakuAnchor();
        enqueueSplitBatch(segs, {
          replyMeta: null,
          color: getOfficialDanmakuColor(vm),
          mode: 1
        });
        setStatus('烂梗已加入分段发送队列（共 ' + segs.length + ' 段）', 'ok');
        return true;
      }
    }
    captureDanmakuAnchor();
    queueDanmaku(clean, 'meme');
    setStatus('已发送烂梗弹幕', 'ok');
    return true;
  }

  function buildMemePickerCss() {
    return [
      '.blex-mm-card{position:fixed;width:338px;max-width:calc(100vw - 20px);display:flex;flex-direction:column;border-radius:12px;background:#fff;border:1px solid rgba(24,25,28,.1);box-shadow:0 12px 32px rgba(24,25,28,.18),0 2px 6px rgba(24,25,28,.08);color:#18191c;font-size:12.5px;pointer-events:auto;overflow:hidden;animation:blexMmIn .14s cubic-bezier(.22,1,.36,1)}',
      '@keyframes blexMmIn{from{opacity:0;transform:translateY(5px)}to{opacity:1;transform:translateY(0)}}',
      '@keyframes blexMmSpin{to{transform:rotate(360deg)}}',
      '.blex-mm-head{display:flex;align-items:center;justify-content:space-between;gap:8px;padding:9px 10px 7px 12px;border-bottom:1px solid #f0f2f5}',
      '.blex-mm-head-left{display:flex;align-items:center;gap:6px;min-width:0;flex:1}',
      '.blex-mm-title{font-size:12.5px;font-weight:700;color:#18191c;white-space:nowrap;flex-shrink:0}',
      '.blex-mm-icon-btn{display:inline-flex;align-items:center;justify-content:center;width:24px;height:24px;padding:0;border:0;border-radius:6px;background:transparent;color:#61666d;cursor:pointer;flex-shrink:0;transition:background-color .12s ease,color .12s ease}',
      '.blex-mm-icon-btn svg{width:14px;height:14px;fill:none;stroke:currentColor;stroke-width:2;stroke-linecap:round;stroke-linejoin:round}',
      '.blex-mm-icon-btn:hover{background:#f1f3f5;color:#18191c}',
      '.blex-mm-mini-btn{height:26px;padding:0 8px;border:1px solid #dcdfe4;border-radius:6px;background:#fff;color:#4e5359;font-size:11.5px;font-weight:600;cursor:pointer;white-space:nowrap;transition:background-color .12s ease,border-color .12s ease,color .12s ease}',
      '.blex-mm-mini-btn:hover{border-color:#c4c9d1;background:#f7f8fa;color:#18191c}',
      '.blex-mm-mini-btn.is-primary{border-color:#00aeec;background:#00aeec;color:#fff}',
      '.blex-mm-mini-btn.is-primary:hover{background:#009ad4;border-color:#009ad4}',
      '.blex-mm-ctrl{padding:8px 10px 7px;border-bottom:1px solid #f0f2f5;background:#fafbfc;display:flex;flex-direction:column;gap:6px}',
      '.blex-mm-search-row{display:flex;align-items:center;gap:5px}',
      '.blex-mm-search-box{position:relative;display:flex;align-items:center;flex:1;min-width:0}',
      '.blex-mm-search{width:100%;height:30px;padding:0 24px 0 9px;border:1px solid #dcdfe4;border-radius:8px;background:#fff;color:#18191c;font-size:12px;outline:none;transition:border-color .14s ease,box-shadow .14s ease}',
      '.blex-mm-search::placeholder{color:#9aa0a6}',
      '.blex-mm-search:focus{border-color:#00aeec;box-shadow:0 0 0 2px rgba(0,174,236,.16)}',
      '.blex-mm-clear{position:absolute;right:4px;width:18px;height:18px;padding:0;border:0;border-radius:50%;background:transparent;color:#9aa0a6;font-size:13px;line-height:18px;cursor:pointer;display:inline-flex;align-items:center;justify-content:center}',
      '.blex-mm-clear:hover{background:#eceff3;color:#4e5359}',
      '.blex-mm-sbtn{display:inline-flex;align-items:center;justify-content:center;gap:3px;height:30px;padding:0 10px;border:1px solid #dcdfe4;border-radius:8px;background:#fff;color:#18191c;font-size:12px;font-weight:600;cursor:pointer;white-space:nowrap;flex-shrink:0;transition:background-color .12s ease,border-color .12s ease,color .12s ease}',
      '.blex-mm-sbtn svg{width:13px;height:13px;fill:none;stroke:currentColor;stroke-width:2;stroke-linecap:round;stroke-linejoin:round}',
      '.blex-mm-sbtn:hover{border-color:#00aeec;color:#008ac5;background:#f0f9ff}',
      '.blex-mm-sbtn.is-rand{border-color:rgba(0,174,236,.36);background:#f0f9ff;color:#0075a8}',
      '.blex-mm-sbtn.is-rand:hover{background:#e0f4fe;border-color:#00aeec}',
      '.blex-mm-sbtn:disabled{opacity:.58;cursor:wait}',
      '.blex-mm-link{padding:0;border:0;background:transparent;color:#008ac5;font-size:11.5px;font-weight:600;cursor:pointer;white-space:nowrap}',
      '.blex-mm-link:hover{color:#00aeec;text-decoration:underline}',
      '.blex-mm-body{display:flex;flex-direction:column}',
      '.blex-mm-subbar{display:flex;align-items:center;justify-content:space-between;gap:8px;padding:7px 11px 4px}',
      '.blex-mm-subbar-left{display:flex;align-items:center;gap:6px;font-size:11.5px;font-weight:600;color:#61666d;min-width:0}',
      '.blex-mm-subbar-btn{display:inline-flex;align-items:center;gap:3px;height:22px;padding:0 7px;border:1px solid #e3e6eb;border-radius:6px;background:#fff;color:#4e5359;font-size:11px;font-weight:600;cursor:pointer;transition:border-color .12s ease,color .12s ease,background-color .12s ease}',
      '.blex-mm-subbar-btn svg{width:12px;height:12px;fill:none;stroke:currentColor;stroke-width:2;stroke-linecap:round;stroke-linejoin:round}',
      '.blex-mm-subbar-btn:hover{border-color:#00aeec;color:#008ac5;background:#f0f9ff}',
      '.blex-mm-subbar-btn.is-spin svg{animation:blexMmSpin .75s linear infinite}',
      '.blex-mm-subbar-btn:disabled{opacity:.58;cursor:wait}',
      '.blex-mm-confirm{padding:4px 11px 11px;display:flex;flex-direction:column;gap:8px}',
      '.blex-mm-orig-box{position:relative;padding:7px 28px 7px 9px;border-radius:8px;background:#f6f7f9;border:1px solid #eceff3;font-size:11.5px;line-height:1.45;color:#61666d;word-break:break-word;max-height:76px;overflow-y:auto}',
      '.blex-mm-orig-box::-webkit-scrollbar{width:4px}',
      '.blex-mm-orig-box::-webkit-scrollbar-thumb{background:#d4d8df;border-radius:99px}',
      '.blex-mm-orig-lbl{font-weight:700;color:#8a9099;margin-right:4px}',
      '.blex-mm-copy-ico{position:absolute;top:5px;right:5px;width:20px;height:20px;padding:0;border:0;border-radius:5px;background:transparent;color:#8a9099;cursor:pointer;display:inline-flex;align-items:center;justify-content:center}',
      '.blex-mm-copy-ico svg{width:12px;height:12px;fill:none;stroke:currentColor;stroke-width:2;stroke-linecap:round;stroke-linejoin:round}',
      '.blex-mm-copy-ico:hover{background:#e6eaef;color:#18191c}',
      '.blex-mm-spin{display:inline-block;width:12px;height:12px;border:2px solid rgba(0,174,236,.25);border-top-color:#00aeec;border-radius:50%;animation:blexMmSpin .7s linear infinite;flex-shrink:0}',
      '.blex-mm-edit-wrap{display:flex;flex-direction:column;gap:4px}',
      '.blex-mm-ta{width:100%;min-height:66px;max-height:132px;padding:7px 9px;border:1px solid #dcdfe4;border-radius:8px;background:#fff;color:#18191c;font:inherit;font-size:12.5px;line-height:1.48;resize:vertical;outline:none;transition:border-color .14s ease,box-shadow .14s ease}',
      '.blex-mm-ta:focus{border-color:#00aeec;box-shadow:0 0 0 2px rgba(0,174,236,.16)}',
      '.blex-mm-edit-foot{display:flex;align-items:center;justify-content:space-between;gap:8px;font-size:11px;color:#8a9099;font-variant-numeric:tabular-nums}',
      '.blex-mm-units.is-multi{color:#008ac5;font-weight:600}',
      '.blex-mm-units.is-over{color:#d97706;font-weight:600}',
      '.blex-mm-actions{display:flex;align-items:center;gap:6px}',
      '.blex-mm-btn{display:inline-flex;align-items:center;justify-content:center;gap:4px;height:30px;padding:0 10px;border:1px solid #dcdfe4;border-radius:8px;background:#fff;color:#18191c;font-size:12px;font-weight:600;cursor:pointer;white-space:nowrap;transition:background-color .12s ease,border-color .12s ease,color .12s ease}',
      '.blex-mm-btn svg{width:13px;height:13px;fill:none;stroke:currentColor;stroke-width:2;stroke-linecap:round;stroke-linejoin:round}',
      '.blex-mm-btn:hover{border-color:#c4c9d1;background:#f7f8fa}',
      '.blex-mm-btn:disabled{opacity:.52;cursor:not-allowed}',
      '.blex-mm-btn.is-primary{flex:1;border-color:#00aeec;background:#00aeec;color:#fff}',
      '.blex-mm-btn.is-primary:hover{background:#009ad4;border-color:#009ad4}',
      '.blex-mm-state-box{min-height:140px;padding:24px 14px;text-align:center;color:#61666d;font-size:12px;line-height:1.55;display:flex;flex-direction:column;align-items:center;justify-content:center;gap:8px}',
      '.blex-mm-state-box.is-err{color:#cf1322}',
      '.blex-mm-list{max-height:282px;overflow-y:auto;padding:4px 8px 8px;display:flex;flex-direction:column;gap:6px}',
      '.blex-mm-list::-webkit-scrollbar{width:5px}',
      '.blex-mm-list::-webkit-scrollbar-thumb{background:#d4d8df;border-radius:99px}',
      '.blex-mm-row{padding:8px 9px;border:1px solid #eceff3;border-radius:8px;background:#fff;display:flex;flex-direction:column;gap:6px;transition:border-color .12s ease,background-color .12s ease}',
      '.blex-mm-row:hover{border-color:rgba(0,174,236,.48);background:#fafdff}',
      '.blex-mm-row-txt{font-size:12.5px;line-height:1.45;color:#18191c;word-break:break-word;cursor:pointer;display:-webkit-box;-webkit-line-clamp:3;-webkit-box-orient:vertical;overflow:hidden}',
      '.blex-mm-row-txt:hover{color:#008ac5}',
      '.blex-mm-row-foot{display:flex;align-items:center;justify-content:space-between;gap:6px}',
      '.blex-mm-row-meta{font-size:10.5px;color:#8a9099;display:inline-flex;align-items:center;gap:4px}',
      '.blex-mm-seg-pill{padding:0 5px;border-radius:99px;background:rgba(0,174,236,.12);color:#008ac5;font-weight:600;line-height:16px}',
      '.blex-mm-row-acts{display:inline-flex;align-items:center;gap:4px;margin-left:auto}',
      '.blex-mm-row-btn{height:22px;padding:0 7px;border:1px solid #dcdfe4;border-radius:5px;background:#fff;color:#4e5359;font-size:11px;font-weight:600;cursor:pointer;transition:background-color .12s ease,border-color .12s ease,color .12s ease}',
      '.blex-mm-row-btn:hover{border-color:#00aeec;color:#008ac5;background:#f0f9ff}',
      '.blex-mm-row-btn.is-send{border-color:#00aeec;background:#00aeec;color:#fff}',
      '.blex-mm-row-btn.is-send:hover{background:#009ad4;border-color:#009ad4}',
      '.blex-mm-list-foot{padding:6px 4px 2px;text-align:center;font-size:11.5px;color:#8a9099}'
    ].join('\n');
  }

  function closeMemePicker() {
    const st = runtime.memePickerState;
    const wasOpen = Boolean(st.open || st.host);
    st.fetchSeq += 1;
    if (st.cleanup) {
      try { st.cleanup(); } catch (error) { /* ignore */ }
      st.cleanup = null;
    }
    if (st.host) {
      try { st.host.remove(); } catch (error) { /* ignore */ }
      st.host = null;
    }
    if (st.btn) {
      try { st.btn.classList.remove('is-open'); } catch (error) { /* ignore */ }
      st.btn = null;
    }
    st.panel = null;
    st.vm = null;
    st.open = false;
    st.randLoading = false;
    st.searchLoading = false;
    return wasOpen;
  }

  function positionMemePicker(card, btn, mountDoc) {
    if (!card || !card.isConnected || !mountDoc) return;
    const view = mountDoc.defaultView || window;
    const vw = mountDoc.documentElement.clientWidth || view.innerWidth || 1280;
    const vh = mountDoc.documentElement.clientHeight || view.innerHeight || 720;
    const edge = 10;
    const gap = 8;
    const cardW = card.offsetWidth || 338;

    let anchorEl = (btn && btn.isConnected && isElementVisibleInDoc(btn, mountDoc)) ? btn : null;
    if (!anchorEl) {
      const best = findBestDanmakuInput(mountDoc);
      if (best && best.input && isElementVisibleInDoc(best.input, mountDoc)) {
        anchorEl = best.input;
      }
    }

    if (anchorEl) {
      const rect = anchorEl.getBoundingClientRect();
      const off = docOffsetToTarget(anchorEl.ownerDocument, mountDoc);
      const aRight = rect.right + off.x;
      const aTop = rect.top + off.y;
      const aBottom = rect.bottom + off.y;
      const left = Math.round(clamp(aRight - cardW, edge, Math.max(edge, vw - cardW - edge)));
      card.style.left = left + 'px';
      if (aTop >= 260 || aTop >= vh - aBottom) {
        card.style.top = 'auto';
        card.style.bottom = Math.round(clamp(vh - aTop + gap, edge, Math.max(edge, vh - 100))) + 'px';
      } else {
        card.style.bottom = 'auto';
        card.style.top = Math.round(clamp(aBottom + gap, edge, Math.max(edge, vh - 100))) + 'px';
      }
      return;
    }

    card.style.left = Math.round(Math.max(edge, vw - cardW - 16)) + 'px';
    card.style.top = 'auto';
    card.style.bottom = '72px';
  }

  function openMemePicker(btn, panel, vm) {
    closeMemePicker();
    closeScPopover();
    const target = resolveToastMountTarget();
    if (!target || !target.container || !target.doc) return;
    const { container, doc: mountDoc } = target;

    const host = mountDoc.createElement('div');
    host.id = 'blex-meme-picker-host';
    host.style.cssText = 'position:fixed;inset:0;width:0;height:0;z-index:2147483647;pointer-events:none;visibility:visible!important;';
    const sr = host.attachShadow({ mode: 'open' });
    sr.innerHTML =
      '<style>:host{all:initial;font-family:-apple-system,BlinkMacSystemFont,"PingFang SC","Hiragino Sans GB","Microsoft YaHei","Segoe UI",sans-serif;color:#18191c}*,*::before,*::after{box-sizing:border-box}button,input,textarea{font:inherit;color:inherit}[hidden]{display:none!important}' +
      buildMemePickerCss() +
      '</style>' +
      '<div class="blex-mm-card" role="dialog" aria-label="sb6657 烂梗助手">' +
      '<div class="blex-mm-head">' +
      '<div class="blex-mm-head-left">' +
      '<span class="blex-mm-title">sb6657 烂梗</span>' +
      '</div>' +
      '<button type="button" class="blex-mm-icon-btn" data-act="close" title="关闭 (Esc)">' + UI_ICONS.close + '</button>' +
      '</div>' +
      '<div class="blex-mm-ctrl">' +
      '<div class="blex-mm-search-row">' +
      '<div class="blex-mm-search-box">' +
      '<input type="text" class="blex-mm-search" data-role="search" placeholder="搜索烂梗，回车查询..." autocomplete="off" spellcheck="false">' +
      '<button type="button" class="blex-mm-clear" data-act="clear-search" title="清空" hidden>×</button>' +
      '</div>' +
      '<button type="button" class="blex-mm-sbtn" data-act="search">搜索</button>' +
      '<button type="button" class="blex-mm-sbtn is-rand" data-act="random" title="随机抽取一条烂梗">' + UI_ICONS.dice + '<span>随机</span></button>' +
      '</div>' +
      '</div>' +
      '<div class="blex-mm-body">' +
      // 确认 / 随机视图
      '<div data-role="confirm-view">' +
      '<div class="blex-mm-subbar">' +
      '<div class="blex-mm-subbar-left" data-role="confirm-title">随机烂梗</div>' +
      '<div data-role="confirm-subact"></div>' +
      '</div>' +
      '<div data-role="confirm-state" hidden></div>' +
      '<div class="blex-mm-confirm" data-role="confirm-content" hidden>' +
      '<div class="blex-mm-orig-box">' +
      '<span class="blex-mm-orig-lbl">原文</span><span data-role="orig-text"></span>' +
      '<button type="button" class="blex-mm-copy-ico" data-act="copy-orig" title="复制原文">' + UI_ICONS.copy + '</button>' +
      '</div>' +
      '<div class="blex-mm-edit-wrap">' +
      '<textarea class="blex-mm-ta" data-role="draft" rows="3" placeholder="待发送弹幕，可直接编辑..."></textarea>' +
      '<div class="blex-mm-edit-foot">' +
      '<span class="blex-mm-units" data-role="units">0 / 40 单位</span>' +
      '<button type="button" class="blex-mm-link" data-act="use-orig" hidden>还原原文</button>' +
      '</div>' +
      '</div>' +
      '<div class="blex-mm-actions">' +
      '<button type="button" class="blex-mm-btn is-primary" data-act="send-draft" title="确认发送 (Ctrl+Enter)">' + UI_ICONS.send + '<span>确认发送</span></button>' +
      '<button type="button" class="blex-mm-btn" data-act="fill-draft" title="填入 B 站弹幕输入框">' + UI_ICONS.refill + '<span>填框</span></button>' +
      '</div>' +
      '</div>' +
      '</div>' +
      // 搜索结果视图
      '<div data-role="search-view" hidden>' +
      '<div class="blex-mm-subbar">' +
      '<div class="blex-mm-subbar-left" data-role="search-status">搜索结果</div>' +
      '<button type="button" class="blex-mm-link" data-act="back-random">回到随机</button>' +
      '</div>' +
      '<div class="blex-mm-list" data-role="search-list"></div>' +
      '</div>' +
      '</div>' +
      '</div>';

    container.appendChild(host);

    const st = runtime.memePickerState;
    st.host = host;
    st.btn = btn || null;
    st.panel = panel || null;
    st.vm = vm || null;
    st.open = true;
    st.mode = 'confirm';
    st.fromSearch = false;
    st.currentIsRandom = false;
    st.currentMeme = null;
    st.searchQuery = '';
    st.searchResults = [];
    st.searchKeys = new Set();
    st.searchPage = 1;
    st.searchTotal = 0;
    st.searchHasMore = false;
    st.searchLoading = false;
    st.searchError = '';
    st.randLoading = false;
    st.randError = '';
    if (btn) btn.classList.add('is-open');

    const card = sr.querySelector('.blex-mm-card');
    const searchEl = sr.querySelector('[data-role="search"]');
    const clearSearchBtn = sr.querySelector('[data-act="clear-search"]');
    const randHeaderBtn = sr.querySelector('[data-act="random"]');

    const confirmViewEl = sr.querySelector('[data-role="confirm-view"]');
    const confirmTitleEl = sr.querySelector('[data-role="confirm-title"]');
    const confirmSubActEl = sr.querySelector('[data-role="confirm-subact"]');
    const confirmStateEl = sr.querySelector('[data-role="confirm-state"]');
    const confirmContentEl = sr.querySelector('[data-role="confirm-content"]');
    const origTextEl = sr.querySelector('[data-role="orig-text"]');
    const draftTa = sr.querySelector('[data-role="draft"]');
    const unitsEl = sr.querySelector('[data-role="units"]');
    const useOrigBtn = sr.querySelector('[data-act="use-orig"]');
    const sendDraftBtn = sr.querySelector('[data-act="send-draft"]');
    const fillDraftBtn = sr.querySelector('[data-act="fill-draft"]');

    const searchViewEl = sr.querySelector('[data-role="search-view"]');
    const searchStatusEl = sr.querySelector('[data-role="search-status"]');
    const searchListEl = sr.querySelector('[data-role="search-list"]');

    let sendingBusy = false;
    const isAlive = () => st.open && st.host === host;
    const getLiveVm = () => (panel && (panel.__vue__ || (panel.wrappedJSObject && panel.wrappedJSObject.__vue__))) || vm;

    const syncPosition = () => {
      if (isAlive()) positionMemePicker(card, btn, mountDoc);
    };

    const updateDraftUnits = () => {
      const clean = normalizeText(draftTa.value);
      const roomLimit = getRoomDanmakuUnitLimit(getLiveVm());
      const u = danmakuUnits(clean);
      const splitOn = !!runtime.config.longDanmakuSplitEnabled;
      const segs = splitOn && clean ? splitDanmakuSegments(clean, roomLimit, '') : [];
      const isMulti = splitOn && segs.length > 1;
      const isOver = !splitOn && u > roomLimit;
      if (isMulti) {
        unitsEl.textContent = u + ' / ' + roomLimit + ' 单位 · 分 ' + segs.length + ' 段发送';
      } else if (isOver) {
        unitsEl.textContent = u + ' / ' + roomLimit + ' 单位（超限将截断）';
      } else {
        unitsEl.textContent = u + ' / ' + roomLimit + ' 单位';
      }
      unitsEl.classList.toggle('is-multi', isMulti);
      unitsEl.classList.toggle('is-over', isOver);
      sendDraftBtn.disabled = sendingBusy || !clean;
      fillDraftBtn.disabled = !clean;
      const orig = st.currentMeme ? st.currentMeme.barrage : '';
      useOrigBtn.hidden = !orig || clean === orig;
    };

    const renderConfirmView = () => {
      if (st.fromSearch) {
        confirmTitleEl.innerHTML = '<button type="button" class="blex-mm-subbar-btn" data-act="back-search">← 返回搜索</button><span>已选烂梗</span>';
        confirmSubActEl.innerHTML = '';
      } else {
        confirmTitleEl.textContent = '随机烂梗';
        confirmSubActEl.innerHTML =
          '<button type="button" class="blex-mm-subbar-btn' + (st.randLoading ? ' is-spin' : '') + '" data-act="random"' + (st.randLoading ? ' disabled' : '') + '>' +
          UI_ICONS.reconnect + '<span>换一条</span></button>';
      }

      randHeaderBtn.disabled = st.randLoading;

      if (st.randLoading && !st.currentMeme) {
        confirmStateEl.hidden = false;
        confirmContentEl.hidden = true;
        confirmStateEl.className = 'blex-mm-state-box';
        confirmStateEl.innerHTML = '<span class="blex-mm-spin"></span><span>正在获取随机烂梗…</span>';
        syncPosition();
        return;
      }
      if (st.randError && !st.currentMeme) {
        confirmStateEl.hidden = false;
        confirmContentEl.hidden = true;
        confirmStateEl.className = 'blex-mm-state-box is-err';
        confirmStateEl.innerHTML =
          '<span>' + escapeHtml(st.randError) + '</span>' +
          '<button type="button" class="blex-mm-mini-btn is-primary" data-act="random">重试</button>';
        syncPosition();
        return;
      }
      if (!st.currentMeme) {
        confirmStateEl.hidden = false;
        confirmContentEl.hidden = true;
        confirmStateEl.className = 'blex-mm-state-box';
        confirmStateEl.innerHTML =
          '<span>点击「随机」抽一条烂梗，或在上方输入关键词搜索</span>' +
          '<button type="button" class="blex-mm-mini-btn is-primary" data-act="random">随机一条</button>';
        syncPosition();
        return;
      }

      confirmStateEl.hidden = true;
      confirmContentEl.hidden = false;
      origTextEl.textContent = st.currentMeme.barrage;
      updateDraftUnits();
      syncPosition();
    };

    const renderSearchView = () => {
      if (st.searchLoading && !st.searchResults.length) {
        searchStatusEl.textContent = '正在搜索「' + st.searchQuery + '」…';
        searchListEl.innerHTML = '<div class="blex-mm-state-box"><span class="blex-mm-spin"></span><span>正在检索烂梗…</span></div>';
        syncPosition();
        return;
      }
      if (st.searchError && !st.searchResults.length) {
        searchStatusEl.textContent = '搜索失败';
        searchListEl.innerHTML =
          '<div class="blex-mm-state-box is-err">' +
          '<span>' + escapeHtml(st.searchError) + '</span>' +
          '<button type="button" class="blex-mm-mini-btn is-primary" data-act="retry-search">重试</button>' +
          '</div>';
        syncPosition();
        return;
      }

      const count = st.searchResults.length;
      const totalSuffix = st.searchTotal > count ? (' / ' + st.searchTotal) : '';
      searchStatusEl.textContent = '「' + st.searchQuery + '」共 ' + (st.searchTotal || count) + ' 条' + (totalSuffix ? ('（已载 ' + count + '）') : '');

      if (!count) {
        searchListEl.innerHTML =
          '<div class="blex-mm-state-box">' +
          '<span>未找到与「' + escapeHtml(st.searchQuery) + '」相关的烂梗</span>' +
          '<button type="button" class="blex-mm-mini-btn is-primary" data-act="random">随机抽一条</button>' +
          '</div>';
        syncPosition();
        return;
      }

      const roomLimit = getRoomDanmakuUnitLimit(getLiveVm());
      const splitOn = !!runtime.config.longDanmakuSplitEnabled;
      let html = '';
      for (let i = 0; i < count; i += 1) {
        const item = st.searchResults[i];
        const segs = splitOn ? splitDanmakuSegments(item.barrage, roomLimit, '') : null;
        const segBadge = segs && segs.length > 1
          ? '<span class="blex-mm-seg-pill">' + segs.length + '段</span>'
          : '';
        html +=
          '<div class="blex-mm-row" data-idx="' + i + '">' +
          '<div class="blex-mm-row-txt" data-row-act="pick" title="' + escapeHtml(item.barrage) + '">' + escapeHtml(item.barrage) + '</div>' +
          '<div class="blex-mm-row-foot">' +
          '<span class="blex-mm-row-meta">' + segBadge + '</span>' +
          '<div class="blex-mm-row-acts">' +
          '<button type="button" class="blex-mm-row-btn" data-row-act="fill" title="将原文填入输入框">填框</button>' +
          '<button type="button" class="blex-mm-row-btn is-send" data-row-act="send" title="直接发送原文">直接发</button>' +
          '<button type="button" class="blex-mm-row-btn" data-row-act="pick" title="预览并编辑后发送">编辑</button>' +
          '</div></div></div>';
      }

      if (st.searchLoading) {
        html += '<div class="blex-mm-list-foot">正在加载下一页…</div>';
      } else if (st.searchError) {
        html += '<div class="blex-mm-list-foot">加载失败，<button type="button" class="blex-mm-link" data-act="load-more">点击重试</button></div>';
      } else if (st.searchHasMore) {
        html += '<div class="blex-mm-list-foot"><button type="button" class="blex-mm-link" data-act="load-more">加载更多</button></div>';
      } else {
        html += '<div class="blex-mm-list-foot">已显示全部 ' + count + ' 条</div>';
      }

      searchListEl.innerHTML = html;
      syncPosition();
    };

    const renderView = () => {
      if (!isAlive()) return;
      clearSearchBtn.hidden = !String(searchEl.value || '').trim();
      confirmViewEl.hidden = st.mode !== 'confirm';
      searchViewEl.hidden = st.mode !== 'search';
      if (st.mode === 'confirm') renderConfirmView();
      else renderSearchView();
    };

    const selectMemeForConfirm = (item, fromSearch) => {
      if (!isAlive() || !item || !item.barrage) return;
      st.mode = 'confirm';
      st.fromSearch = !!fromSearch;
      st.currentIsRandom = !fromSearch;
      st.currentMeme = { id: item.id || '', barrage: item.barrage };
      draftTa.value = item.barrage;
      renderView();
    };

    const loadRandomMeme = async () => {
      if (!isAlive()) return;
      const seq = ++st.fetchSeq;
      st.mode = 'confirm';
      st.fromSearch = false;
      st.randLoading = true;
      st.randError = '';
      st.currentMeme = null;
      draftTa.value = '';
      renderView();

      try {
        const meme = await fetchSb6657RandomMeme();
        if (!isAlive() || seq !== st.fetchSeq) return;
        st.randLoading = false;
        selectMemeForConfirm(meme, false);
      } catch (error) {
        logError('sb6657 random', error);
        if (!isAlive() || seq !== st.fetchSeq) return;
        st.randLoading = false;
        st.randError = (error && error.message) || '获取随机烂梗失败';
        renderView();
      }
    };

    const runSearch = async (keyword, pageNum) => {
      const q = normalizeText(keyword);
      if (!q) {
        st.mode = 'confirm';
        st.fromSearch = false;
        if (!st.currentMeme || !st.currentIsRandom) loadRandomMeme();
        else renderView();
        return;
      }
      const isFirst = !pageNum || pageNum <= 1;
      if (!isFirst && (st.searchLoading || !st.searchHasMore)) return;

      const seq = ++st.fetchSeq;
      st.mode = 'search';
      st.searchQuery = q;
      st.searchLoading = true;
      st.searchError = '';
      if (isFirst) {
        st.searchPage = 1;
        st.searchTotal = 0;
        st.searchHasMore = false;
        st.searchResults = [];
        st.searchKeys = new Set();
        searchListEl.scrollTop = 0;
      }
      renderView();

      const targetPage = isFirst ? 1 : (st.searchPage + 1);
      try {
        const res = await searchSb6657Memes(q, targetPage);
        if (!isAlive() || seq !== st.fetchSeq) return;
        st.searchLoading = false;
        st.searchPage = targetPage;
        if (res.total > 0 || isFirst) st.searchTotal = res.total;
        for (let i = 0; i < res.list.length; i += 1) {
          const item = res.list[i];
          const k = item.id || item.barrage;
          if (st.searchKeys.has(k)) continue;
          st.searchKeys.add(k);
          st.searchResults.push(item);
        }
        st.searchHasMore = !res.isLastPage && res.list.length > 0 &&
          (st.searchTotal > 0 ? st.searchResults.length < st.searchTotal : true);
        renderView();
      } catch (error) {
        logError('sb6657 search', error);
        if (!isAlive() || seq !== st.fetchSeq) return;
        st.searchLoading = false;
        st.searchError = (error && error.message) || '搜索烂梗失败';
        renderView();
      }
    };

    const handleSendText = async (rawText) => {
      if (sendingBusy) return;
      const clean = normalizeText(rawText);
      if (!clean) return;
      sendingBusy = true;
      updateDraftUnits();
      try {
        const sent = await dispatchMemeDanmaku(clean, getLiveVm());
        if (sent && isAlive()) closeMemePicker();
      } finally {
        sendingBusy = false;
        if (isAlive()) updateDraftUnits();
      }
    };

    const handleFillText = (rawText) => {
      const clean = normalizeText(rawText);
      if (!clean) return;
      const res = fillChatInput(clean);
      if (res && res.ok) {
        setStatus('已将烂梗填入弹幕输入框', 'ok');
        closeMemePicker();
      }
    };

    searchEl.addEventListener('input', () => {
      clearSearchBtn.hidden = !String(searchEl.value || '').trim();
    });

    searchEl.addEventListener('keydown', (event) => {
      if (event.key === 'Enter' && !event.isComposing) {
        event.preventDefault();
        event.stopPropagation();
        runSearch(searchEl.value, 1);
      }
    });

    draftTa.addEventListener('input', () => {
      updateDraftUnits();
    });

    draftTa.addEventListener('keydown', (event) => {
      if (event.key === 'Enter' && (event.ctrlKey || event.metaKey)) {
        event.preventDefault();
        event.stopPropagation();
        handleSendText(draftTa.value);
      }
    });

    searchListEl.addEventListener('scroll', () => {
      if (st.mode !== 'search' || st.searchLoading || !st.searchHasMore) return;
      if (searchListEl.scrollTop + searchListEl.clientHeight >= searchListEl.scrollHeight - 40) {
        runSearch(st.searchQuery, st.searchPage + 1);
      }
    }, { passive: true });

    card.addEventListener('keydown', (event) => {
      if (event.key === 'Escape' && !event.altKey && !event.ctrlKey && !event.metaKey && !event.shiftKey) {
        event.preventDefault();
        event.stopPropagation();
        closeMemePicker();
        return;
      }
      event.stopPropagation();
    });
    card.addEventListener('keyup', (event) => { event.stopPropagation(); });
    card.addEventListener('keypress', (event) => { event.stopPropagation(); });

    card.addEventListener('click', (event) => {
      const rowActEl = event.target && event.target.closest && event.target.closest('[data-row-act]');
      if (rowActEl) {
        const row = rowActEl.closest('.blex-mm-row');
        const idx = row ? Number(row.dataset.idx) : -1;
        const item = idx >= 0 ? st.searchResults[idx] : null;
        if (!item) return;
        const rAct = rowActEl.dataset.rowAct;
        event.preventDefault();
        event.stopPropagation();
        if (rAct === 'send') handleSendText(item.barrage);
        else if (rAct === 'fill') handleFillText(item.barrage);
        else if (rAct === 'pick') selectMemeForConfirm(item, true);
        return;
      }

      const actEl = event.target && event.target.closest && event.target.closest('[data-act]');
      if (!actEl) return;
      const act = actEl.dataset.act;
      event.preventDefault();
      event.stopPropagation();

      if (act === 'close') {
        closeMemePicker();
      } else if (act === 'clear-search') {
        searchEl.value = '';
        clearSearchBtn.hidden = true;
        if (st.mode === 'search') {
          st.mode = 'confirm';
          st.fromSearch = false;
          if (!st.currentMeme || !st.currentIsRandom) loadRandomMeme();
          else renderView();
        }
        try { searchEl.focus(); } catch (error) { /* ignore */ }
      } else if (act === 'search') {
        runSearch(searchEl.value, 1);
      } else if (act === 'retry-search') {
        runSearch(st.searchQuery, 1);
      } else if (act === 'load-more') {
        runSearch(st.searchQuery, st.searchPage + 1);
      } else if (act === 'random') {
        loadRandomMeme();
      } else if (act === 'back-search') {
        st.mode = 'search';
        renderView();
      } else if (act === 'back-random') {
        st.mode = 'confirm';
        st.fromSearch = false;
        if (!st.currentMeme || !st.currentIsRandom) loadRandomMeme();
        else renderView();
      } else if (act === 'copy-orig') {
        if (st.currentMeme) copyText(st.currentMeme.barrage);
      } else if (act === 'use-orig') {
        if (st.currentMeme) {
          draftTa.value = st.currentMeme.barrage;
          updateDraftUnits();
        }
      } else if (act === 'send-draft') {
        handleSendText(draftTa.value);
      } else if (act === 'fill-draft') {
        handleFillText(draftTa.value);
      }
    });

    const onOutsideMouseDown = (event) => {
      const path = typeof event.composedPath === 'function' ? event.composedPath() : [];
      if (event.target === host || path.includes(host)) return;
      if (btn && (event.target === btn || btn.contains(event.target) || path.includes(btn))) return;
      closeMemePicker();
    };
    const onReposition = () => {
      if (btn && !btn.isConnected) { closeMemePicker(); return; }
      syncPosition();
    };

    const docs = accessibleDocs();
    for (let i = 0; i < docs.length; i += 1) {
      try { docs[i].addEventListener('mousedown', onOutsideMouseDown, true); } catch (error) { /* ignore */ }
    }
    const mountWin = mountDoc.defaultView || window;
    mountWin.addEventListener('resize', onReposition, true);
    mountWin.addEventListener('scroll', onReposition, true);
    if (btn && btn.ownerDocument && btn.ownerDocument.defaultView && btn.ownerDocument.defaultView !== mountWin) {
      btn.ownerDocument.defaultView.addEventListener('resize', onReposition, true);
      btn.ownerDocument.defaultView.addEventListener('scroll', onReposition, true);
    }

    st.cleanup = () => {
      for (let i = 0; i < docs.length; i += 1) {
        try { docs[i].removeEventListener('mousedown', onOutsideMouseDown, true); } catch (error) { /* ignore */ }
      }
      try { mountWin.removeEventListener('resize', onReposition, true); } catch (error) { /* ignore */ }
      try { mountWin.removeEventListener('scroll', onReposition, true); } catch (error) { /* ignore */ }
      if (btn && btn.ownerDocument && btn.ownerDocument.defaultView && btn.ownerDocument.defaultView !== mountWin) {
        try { btn.ownerDocument.defaultView.removeEventListener('resize', onReposition, true); } catch (error) { /* ignore */ }
        try { btn.ownerDocument.defaultView.removeEventListener('scroll', onReposition, true); } catch (error) { /* ignore */ }
      }
    };

    renderView();
    requestAnimationFrame(() => { syncPosition(); });
    loadRandomMeme();
  }

  function toggleMemePicker(btn, panel, vm) {
    const st = runtime.memePickerState;
    if (st.open && st.btn === btn) {
      closeMemePicker();
      return;
    }
    openMemePicker(btn, panel, vm);
  }

  function installMemePickerButton(panel, vm) {
    if (!panel || !panel.isConnected || panel.querySelector('.blex-meme-picker-btn')) return;
    const host = ensureChatToolBtnGroup(panel);
    if (!host) return;
    const doc = panel.ownerDocument || document;
    injectInputEnhancerStyle(doc);
    const btn = doc.createElement('button');
    btn.type = 'button';
    btn.className = 'blex-meme-picker-btn';
    btn.innerHTML = UI_ICONS.meme;
    btn.title = 'sb6657 烂梗 · 随机 / 搜索';
    btn.setAttribute('aria-label', '打开烂梗浮卡');
    btn.addEventListener('mousedown', (event) => {
      event.preventDefault();
      event.stopPropagation();
    });
    btn.addEventListener('click', (event) => {
      event.preventDefault();
      event.stopPropagation();
      const liveVm = (panel && (panel.__vue__ || (panel.wrappedJSObject && panel.wrappedJSObject.__vue__))) || vm;
      toggleMemePicker(btn, panel, liveVm);
    });
    host.insertBefore(btn, host.firstChild);
  }

  // ---------------------------------------------------------------- Super Chat 按房间历史（捕获 + 顶部锚定 Popconfirm + 独立标签页）
  function getScLogMaxItems() {
    const n = Number(runtime.config.scLogMaxItems);
    return Number.isFinite(n) && n > 0
      ? clamp(Math.round(n), MIN_SC_LOG_LIMIT, MAX_SC_LOG_LIMIT)
      : DEFAULT_SC_LOG_LIMIT;
  }

  function scTierColor(price, rawColor) {
    const c = String(rawColor || '').trim();
    if (/^#[0-9a-fA-F]{6}$/.test(c)) return c;
    const p = Number(price) || 0;
    if (p >= 2000) return '#ab1a32';
    if (p >= 1000) return '#e54d4d';
    if (p >= 500) return '#e09443';
    if (p >= 100) return '#e2b52b';
    if (p >= 50) return '#427d9e';
    return '#2a60b2';
  }

  function normalizeScTimestampMs(raw) {
    if (!raw || typeof raw !== 'object') return Date.now();
    const cands = [raw.start_time, raw.startTime, raw.ts, raw.send_time, raw.create_time, raw.startCountingTime];
    for (let i = 0; i < cands.length; i += 1) {
      const n = Number(cands[i]);
      if (!Number.isFinite(n) || n <= 0) continue;
      if (n >= 1e12) return Math.round(n);
      if (n >= 1e9) return Math.round(n * 1000);
    }
    return Date.now();
  }

  function formatScTimeShort(ts) {
    const d = new Date(ts);
    if (!Number.isFinite(d.getTime())) return '--:--:--';
    const now = new Date();
    const sameDay = d.getFullYear() === now.getFullYear() &&
      d.getMonth() === now.getMonth() &&
      d.getDate() === now.getDate();
    const hh = String(d.getHours()).padStart(2, '0');
    const mm = String(d.getMinutes()).padStart(2, '0');
    const ss = String(d.getSeconds()).padStart(2, '0');
    if (sameDay) return hh + ':' + mm + ':' + ss;
    return String(d.getMonth() + 1).padStart(2, '0') + '-' + String(d.getDate()).padStart(2, '0') + ' ' + hh + ':' + mm + ':' + ss;
  }

  function normalizeScRecord(raw) {
    if (!raw || typeof raw !== 'object') return null;
    const message = normalizeText(raw.message || raw.content || raw.text || '');
    const messageTrans = normalizeText(raw.message_trans || raw.messageTrans || '');
    if (!message && !messageTrans) return null;

    const uidVal = raw.uid ||
      (raw.uinfo && raw.uinfo.uid) ||
      (raw.user_info && raw.user_info.uid) ||
      (raw.userInfo && raw.userInfo.uid) || '';
    const uid = uidVal ? String(uidVal).trim() : '';

    const uname = normalizeText(
      raw.uname ||
      raw.username ||
      raw.userName ||
      (raw.user_info && raw.user_info.uname) ||
      (raw.userInfo && (raw.userInfo.uname || raw.userInfo.name)) ||
      (raw.uinfo && raw.uinfo.base && raw.uinfo.base.name) ||
      ''
    ) || (uid ? ('UID ' + uid) : '未知用户');

    const rawId = raw.id || raw.sc_id || raw.scId || raw.message_id || '';
    const id = rawId && String(rawId) !== '0' ? String(rawId).trim() : '';
    const priceNum = Number(raw.price != null ? raw.price : (raw.rmb != null ? raw.rmb : 0));
    const price = Number.isFinite(priceNum) && priceNum >= 0 ? Math.round(priceNum * 100) / 100 : 0;
    const ts = normalizeScTimestampMs(raw);
    const color = scTierColor(
      price,
      raw.color || raw.background_price_color || raw.backgroundPriceColor || raw.background_bottom_color || raw.backgroundBottomColor
    );
    const isMystery = Boolean(
      raw.isMystery ||
      raw.is_mystery ||
      (raw.userInfo && raw.userInfo.isMystery) ||
      (raw.uinfo && raw.uinfo.base && raw.uinfo.base.is_mystery)
    );

    if (uid && uname && !uname.startsWith('UID ')) runtime.uidNameCache.set(uid, uname);

    return {
      id: id,
      uid: uid,
      uname: uname,
      message: message || messageTrans,
      messageTrans: (messageTrans && messageTrans !== message) ? messageTrans : '',
      price: price,
      ts: ts,
      color: color,
      isMystery: isMystery
    };
  }

  function serializeScEntry(e) {
    const out = {
      id: e.id || '',
      uid: e.uid || '',
      uname: e.uname || '',
      message: e.message || '',
      price: Number(e.price) || 0,
      ts: Number(e.ts) || Date.now(),
      color: e.color || ''
    };
    if (e.messageTrans) out.messageTrans = e.messageTrans;
    if (e.isMystery) out.isMystery = true;
    return out;
  }

  function scEntryDedupKey(item) {
    if (item.id) return 'id:' + item.id;
    return 'k:' + Math.floor((Number(item.ts) || 0) / 1000) + '\0' + (item.uid || '') + '\0' + (item.message || '');
  }

  function mergeScLogs(primary, secondary) {
    const byKey = new Map();
    const put = (raw) => {
      const item = normalizeScRecord(raw);
      if (!item) return;
      const key = scEntryDedupKey(item);
      const prev = byKey.get(key);
      if (!prev) {
        byKey.set(key, item);
        return;
      }
      byKey.set(key, {
        id: prev.id || item.id,
        uid: prev.uid || item.uid,
        uname: (prev.uname && !prev.uname.startsWith('UID ')) ? prev.uname : (item.uname || prev.uname),
        message: prev.message || item.message,
        messageTrans: prev.messageTrans || item.messageTrans,
        price: prev.price || item.price,
        ts: (prev.ts && item.ts) ? Math.min(prev.ts, item.ts) : (prev.ts || item.ts),
        color: prev.color || item.color,
        isMystery: Boolean(prev.isMystery || item.isMystery)
      });
    };
    (primary || []).forEach(put);
    (secondary || []).forEach(put);

    const merged = Array.from(byKey.values());
    merged.sort((a, b) => (b.ts - a.ts) || (Number(b.id || 0) - Number(a.id || 0)));
    const limit = getScLogMaxItems();
    if (merged.length > limit) merged.length = limit;
    return merged;
  }

  function readPersistedScLog(roomId) {
    const rid = String(roomId || '').trim();
    if (!rid) return [];
    const raw = readStorageRaw(SC_LOG_KEY_PREFIX + rid);
    if (!raw) return [];
    try {
      const parsed = JSON.parse(raw);
      if (!Array.isArray(parsed)) return [];
      return mergeScLogs(parsed, []);
    } catch (error) {
      logError('readPersistedScLog ' + rid, error);
      return [];
    }
  }

  function trimScLogInPlace() {
    const limit = getScLogMaxItems();
    if (runtime.scLog.length > limit) {
      runtime.scLog.length = limit;
      return true;
    }
    return false;
  }

  function saveScLogForCurrentRoom() {
    if (!isTopFrame()) return;
    const rid = resolveSendLogRoomId();
    if (!rid) return;
    trimScLogInPlace();
    writeStorageRaw(SC_LOG_KEY_PREFIX + rid, JSON.stringify(runtime.scLog.map(serializeScEntry)));
  }

  function syncScLogRoom(nextRoomId, opts) {
    if (!isTopFrame()) return;
    const target = String(nextRoomId || '').trim();
    const isNavigation = !!(opts && opts.isNavigation);
    const forceReload = !!(opts && opts.forceReload);

    if (!target) {
      if (isNavigation) {
        runtime.scLog = [];
        runtime.scLogRoomId = '';
        updateScDockBadges();
        refreshScPopoverIfOpen();
        renderScLog();
      }
      return;
    }

    const prevRoomId = runtime.scLogRoomId;
    if (prevRoomId === target && !forceReload) return;

    const storedTarget = readPersistedScLog(target);
    if (!prevRoomId) {
      runtime.scLog = mergeScLogs(runtime.scLog, storedTarget);
    } else if (isNavigation) {
      runtime.scLog = storedTarget;
      closeScPopover();
    } else {
      const shortStored = readPersistedScLog(prevRoomId);
      runtime.scLog = mergeScLogs(runtime.scLog, mergeScLogs(shortStored, storedTarget));
      if (shortStored.length) writeStorageRaw(SC_LOG_KEY_PREFIX + prevRoomId, '[]');
    }

    runtime.scLogRoomId = target;
    saveScLogForCurrentRoom();
    updateScDockBadges();
    refreshScPopoverIfOpen();
    renderScLog();
  }

  function clearScLog() {
    runtime.scLog = [];
    const rid = resolveSendLogRoomId();
    if (rid) writeStorageRaw(SC_LOG_KEY_PREFIX + rid, '[]');
    updateScDockBadges();
    refreshScPopoverIfOpen();
    renderScLog();
    setStatus('当前房间 Super Chat 记录已清空', 'ok');
  }

  function ingestSuperChatRecords(rawItems) {
    if (!isTopFrame() || !Array.isArray(rawItems) || !rawItems.length) return 0;
    const rid = resolveSendLogRoomId();
    if (rid && runtime.scLogRoomId !== rid) syncScLogRoom(rid, { isNavigation: false });

    const beforeKeys = new Set(runtime.scLog.map(scEntryDedupKey));
    const merged = mergeScLogs(runtime.scLog, rawItems);
    let added = 0;
    for (let i = 0; i < merged.length; i += 1) {
      if (!beforeKeys.has(scEntryDedupKey(merged[i]))) added += 1;
    }
    const changed = added > 0 || merged.length !== runtime.scLog.length;
    runtime.scLog = merged;
    if (changed) {
      saveScLogForCurrentRoom();
      updateScDockBadges();
      refreshScPopoverIfOpen();
      renderScLog();
    }
    return added;
  }

  async function fetchActiveSuperChats(force) {
    if (!isTopFrame()) return { ok: false, fetched: 0, added: 0 };
    const roomId = await getVerifiedRoomId();
    if (!roomId) return { ok: false, fetched: 0, added: 0 };
    if (!force && runtime.scInitialFetchedRoom === roomId) {
      return { ok: true, fetched: 0, added: 0 };
    }
    runtime.scInitialFetchedRoom = roomId;
    try {
      const resp = await fetch('https://api.live.bilibili.com/av/v1/SuperChat/getMessageList?room_id=' + encodeURIComponent(roomId), { credentials: 'include' });
      const data = await resp.json();
      if (data && data.code === 0) {
        const list = (data.data && Array.isArray(data.data.list)) ? data.data.list : [];
        const added = list.length ? ingestSuperChatRecords(list) : 0;
        return { ok: true, fetched: list.length, added: added };
      }
    } catch (error) { logError('fetchActiveSuperChats', error); }
    return { ok: false, fetched: 0, added: 0 };
  }

  function attachSuperChatStoreWatcher(vm) {
    if (!isTopFrame() || !vm || !vm.$store) return;
    const store = vm.$store;
    if (runtime.scStoreSubscribed.has(store)) return;
    runtime.scStoreSubscribed.add(store);

    try {
      const scState = store.state && store.state.superChat;
      if (scState) {
        const seed = [];
        if (Array.isArray(scState.superChatList) && scState.superChatList.length) {
          seed.push.apply(seed, scState.superChatList);
        }
        if (scState.currentSuperChat) seed.push(scState.currentSuperChat);
        if (seed.length) ingestSuperChatRecords(seed);
      }
    } catch (error) { /* ignore */ }

    if (typeof store.subscribe === 'function') {
      try {
        store.subscribe((mutation) => {
          if (!mutation || !mutation.type) return;
          const t = String(mutation.type);
          const p = mutation.payload;
          if (!p) return;
          if (t === 'superChat/SET_SUPER_CHAT_LIST' || t === 'superChat/SET_PRE_SUPER_CHAT_LIST') {
            if (p.item) ingestSuperChatRecords([p.item]);
          } else if (t === 'superChat/SET_SUPER_CHAT_LIST_BATCH') {
            if (Array.isArray(p.items) && p.items.length) ingestSuperChatRecords(p.items);
          } else if (t === 'superChat/SET_CURRENT_SUPER_CHAT' || t === 'superChat/GET_CURRENT_SUPER_CHAT') {
            if (p.current) ingestSuperChatRecords([p.current]);
          }
        });
      } catch (error) { logError('subscribe superChat store', error); }
    }
  }

  function atScSender(uid, uname, isMystery) {
    const docs = accessibleDocs();
    for (let i = 0; i < docs.length; i += 1) {
      const panel = docs[i].querySelector('#chat-control-panel-vm');
      const vm = panel && (panel.__vue__ || (panel.wrappedJSObject && panel.wrappedJSObject.__vue__));
      if (vm) {
        return applyAtTarget(vm, panel, { uid: uid, uname: uname, isMystery: Boolean(isMystery) });
      }
    }
    setStatus('未找到弹幕输入组件，无法 @ 对方', 'warn');
    return false;
  }

  function updateScDockBadges() {
    const count = runtime.scLog.length;
    const docs = accessibleDocs();
    for (let i = 0; i < docs.length; i += 1) {
      try {
        const btns = docs[i].querySelectorAll('.blex-sc-dock-btn');
        for (let j = 0; j < btns.length; j += 1) {
          const cntEl = btns[j].querySelector('[data-role="sc-dock-count"]');
          if (cntEl) cntEl.textContent = count > 0 ? String(count) : '';
          btns[j].title = 'Super Chat 历史（当前房间 ' + count + ' 条）';
        }
      } catch (error) { /* ignore */ }
    }
  }

  function installScAnchorButton(doc) {
    if (!doc || !doc.body) return;
    if (doc.querySelector('.blex-sc-dock-btn')) {
      updateScDockBadges();
      return;
    }
    const payNote = doc.querySelector('#pay-note-panel-vm');
    const overlay = payNote && payNote.parentElement && payNote.parentElement.classList && payNote.parentElement.classList.contains('chat-overlay-layer')
      ? payNote.parentElement
      : null;
    const chatPanel = doc.querySelector('.chat-history-panel');
    if (!overlay && !chatPanel) return;

    injectInputEnhancerStyle(doc);
    const bar = doc.createElement('div');
    bar.className = 'blex-sc-anchor-bar' + (overlay ? '' : ' is-fallback');

    const btn = doc.createElement('button');
    btn.type = 'button';
    btn.className = 'blex-sc-dock-btn';
    btn.innerHTML = UI_ICONS.sc + '<span>SC</span><span class="blex-sc-dock-cnt" data-role="sc-dock-count">' + (runtime.scLog.length > 0 ? String(runtime.scLog.length) : '') + '</span>';
    btn.title = 'Super Chat 历史（当前房间 ' + runtime.scLog.length + ' 条）';
    btn.setAttribute('aria-label', '查看 Super Chat 历史');
    btn.addEventListener('mousedown', (event) => {
      event.preventDefault();
      event.stopPropagation();
    });
    btn.addEventListener('click', (event) => {
      event.preventDefault();
      event.stopPropagation();
      toggleScPopover(btn);
    });
    bar.appendChild(btn);

    if (overlay && payNote) {
      if (payNote.nextSibling) overlay.insertBefore(bar, payNote.nextSibling);
      else overlay.appendChild(bar);
    } else if (chatPanel) {
      chatPanel.insertBefore(bar, chatPanel.firstChild);
    }
  }

  function filterScEntries(entries, query) {
    const q = String(query || '').trim().toLowerCase();
    if (!q) return entries;
    return entries.filter((item) =>
      String(item.uname || '').toLowerCase().includes(q) ||
      String(item.uid || '').includes(q) ||
      String(item.message || '').toLowerCase().includes(q) ||
      String(item.messageTrans || '').toLowerCase().includes(q)
    );
  }

  function sumScPrice(entries) {
    let total = 0;
    for (let i = 0; i < entries.length; i += 1) {
      total += Number(entries[i].price) || 0;
    }
    return Math.round(total * 100) / 100;
  }

  function buildScPopoverCss() {
    return [
      '.blex-sc-card{position:fixed;width:328px;max-width:calc(100vw - 20px);display:flex;flex-direction:column;border-radius:12px;background:#fff;border:1px solid rgba(24,25,28,.12);box-shadow:0 14px 36px rgba(24,25,28,.2),0 2px 8px rgba(24,25,28,.08);color:#18191c;font-size:12.5px;pointer-events:auto;overflow:hidden;animation:blexScIn .14s cubic-bezier(.22,1,.36,1)}',
      '@keyframes blexScIn{from{opacity:0;transform:translateY(-5px)}to{opacity:1;transform:translateY(0)}}',
      '.blex-sc-head{display:flex;align-items:center;justify-content:space-between;gap:6px;padding:9px 10px 8px 12px;border-bottom:1px solid #eef0f3;background:#fafbfc}',
      '.blex-sc-title-wrap{display:flex;align-items:center;gap:6px;min-width:0;flex-wrap:wrap}',
      '.blex-sc-title{font-size:12.5px;font-weight:700;color:#18191c;white-space:nowrap}',
      '.blex-sc-pill{font-size:11px;font-weight:600;color:#2a60b2;background:rgba(42,96,178,.1);border-radius:99px;padding:1px 7px;font-variant-numeric:tabular-nums;white-space:nowrap}',
      '.blex-sc-pill.is-sum{color:#b45309;background:rgba(245,158,11,.14)}',
      '.blex-sc-head-acts{display:inline-flex;align-items:center;gap:3px;flex-shrink:0}',
      '.blex-sc-text-btn{height:24px;padding:0 7px;border:0;border-radius:6px;background:transparent;color:#4e5359;font-size:11.5px;font-weight:500;cursor:pointer;white-space:nowrap;transition:background-color .12s ease,color .12s ease}',
      '.blex-sc-text-btn:hover{background:#eceff3;color:#18191c}',
      '.blex-sc-text-btn.is-danger{color:#c92a37}',
      '.blex-sc-text-btn.is-armed{background:#fef0f1;color:#c92a37;font-weight:600}',
      '.blex-sc-icon-btn{display:inline-flex;align-items:center;justify-content:center;width:24px;height:24px;padding:0;border:0;border-radius:6px;background:transparent;color:#61666d;cursor:pointer;transition:background-color .12s ease,color .12s ease}',
      '.blex-sc-icon-btn svg{width:14px;height:14px;fill:none;stroke:currentColor;stroke-width:2;stroke-linecap:round;stroke-linejoin:round}',
      '.blex-sc-icon-btn:hover{background:#eceff3;color:#18191c}',
      '.blex-sc-icon-btn.is-spin svg{animation:blexScSpin .8s linear infinite}',
      '@keyframes blexScSpin{to{transform:rotate(360deg)}}',
      '.blex-sc-search-wrap{padding:8px 10px;border-bottom:1px solid #eef0f3;background:#fff}',
      '.blex-sc-search-box{position:relative;display:flex;align-items:center}',
      '.blex-sc-search{width:100%;height:30px;padding:0 26px 0 10px;border:1px solid #dcdfe4;border-radius:8px;background:#fafbfc;color:#18191c;font-size:12px;outline:none;transition:border-color .14s ease,background-color .14s ease,box-shadow .14s ease}',
      '.blex-sc-search:focus{border-color:#00aeec;background:#fff;box-shadow:0 0 0 2px rgba(0,174,236,.16)}',
      '.blex-sc-clear{position:absolute;right:5px;width:18px;height:18px;padding:0;border:0;border-radius:50%;background:transparent;color:#9aa0a6;font-size:13px;line-height:18px;cursor:pointer;display:inline-flex;align-items:center;justify-content:center}',
      '.blex-sc-clear:hover{background:#eceff3;color:#4e5359}',
      '.blex-sc-list{max-height:368px;overflow-y:auto;padding:8px;display:flex;flex-direction:column;gap:7px;background:#f7f8fa}',
      '.blex-sc-list::-webkit-scrollbar{width:5px}',
      '.blex-sc-list::-webkit-scrollbar-thumb{background:#cfd4da;border-radius:99px}',
      '.blex-sc-item{padding:8px 10px;border-radius:9px;background:#fff;border:1px solid #e7e9ec;border-left:3.5px solid var(--sc-color,#2a60b2);display:flex;flex-direction:column;gap:5px;box-shadow:0 1px 2px rgba(24,25,28,.04)}',
      '.blex-sc-item-top{display:flex;align-items:center;justify-content:space-between;gap:8px}',
      '.blex-sc-sender{display:flex;align-items:baseline;gap:5px;min-width:0;flex:1}',
      '.blex-sc-uname{font-size:12.5px;font-weight:700;color:#18191c;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}',
      '.blex-sc-uid{font-size:10.5px;color:#8a9099;font-family:ui-monospace,SFMono-Regular,Consolas,monospace;font-variant-numeric:tabular-nums;white-space:nowrap;flex-shrink:0}',
      '.blex-sc-price{flex-shrink:0;padding:1px 7px;border-radius:99px;background:var(--sc-color,#2a60b2);color:#fff;font-size:11px;font-weight:700;font-variant-numeric:tabular-nums;line-height:16px}',
      '.blex-sc-msg{font-size:12.5px;line-height:1.5;color:#18191c;word-break:break-word;white-space:pre-wrap;user-select:text}',
      '.blex-sc-trans{font-size:11.5px;line-height:1.45;color:#61666d;padding-top:3px;border-top:1px dashed #eceff3;word-break:break-word}',
      '.blex-sc-item-foot{display:flex;align-items:center;justify-content:space-between;gap:8px;padding-top:2px}',
      '.blex-sc-time{font-size:11px;color:#757b82;font-variant-numeric:tabular-nums}',
      '.blex-sc-item-acts{display:inline-flex;align-items:center;gap:6px}',
      '.blex-sc-act{height:20px;padding:0 7px;border:1px solid #dcdfe4;border-radius:5px;background:#fafbfc;color:#4e5359;font-size:11px;font-weight:500;cursor:pointer;transition:all .12s ease}',
      '.blex-sc-act:hover{border-color:#00aeec;background:#f0faff;color:#007eb3}',
      '.blex-sc-empty{padding:28px 14px;text-align:center;color:#757b82;font-size:12px;line-height:1.6}'
    ].join('\n');
  }

  function closeScPopover() {
    const st = runtime.scPopoverState;
    const wasOpen = Boolean(st.open || st.host);
    clearTimeout(st.clearArmTimer);
    st.clearArmTimer = 0;
    st.clearArmedUntil = 0;
    if (st.cleanup) {
      try { st.cleanup(); } catch (error) { /* ignore */ }
      st.cleanup = null;
    }
    if (st.host) {
      try { st.host.remove(); } catch (error) { /* ignore */ }
      st.host = null;
    }
    if (st.btn) {
      try { st.btn.classList.remove('is-open'); } catch (error) { /* ignore */ }
      st.btn = null;
    }
    st.open = false;
    return wasOpen;
  }

  function positionScPopover(card, btn, mountDoc) {
    if (!card || !card.isConnected || !btn || !btn.isConnected || !mountDoc) return;
    const view = mountDoc.defaultView || window;
    const vw = mountDoc.documentElement.clientWidth || view.innerWidth || 1280;
    const vh = mountDoc.documentElement.clientHeight || view.innerHeight || 720;
    const rect = btn.getBoundingClientRect();
    const off = docOffsetToTarget(btn.ownerDocument, mountDoc);
    const btnRight = rect.right + off.x;
    const btnTop = rect.top + off.y;
    const btnBottom = rect.bottom + off.y;

    const edge = 10;
    const gap = 6;
    const cardW = card.offsetWidth || 328;
    const left = Math.round(clamp(btnRight - cardW, edge, Math.max(edge, vw - cardW - edge)));
    card.style.left = left + 'px';

    const spaceBelow = vh - btnBottom - gap - edge;
    const spaceAbove = btnTop - gap - edge;
    if (spaceBelow >= 220 || spaceBelow >= spaceAbove) {
      card.style.bottom = 'auto';
      card.style.top = Math.round(clamp(btnBottom + gap, edge, Math.max(edge, vh - 120))) + 'px';
    } else {
      card.style.top = 'auto';
      card.style.bottom = Math.round(clamp(vh - btnTop + gap, edge, Math.max(edge, vh - 120))) + 'px';
    }
  }

  function renderScPopoverContent() {
    const st = runtime.scPopoverState;
    if (!st.open || !st.host || !st.host.shadowRoot) return;
    const sr = st.host.shadowRoot;
    const listEl = sr.querySelector('[data-role="sc-pop-list"]');
    const countEl = sr.querySelector('[data-role="sc-pop-count"]');
    const sumEl = sr.querySelector('[data-role="sc-pop-sum"]');
    const clearSearchBtn = sr.querySelector('[data-act="clear-search"]');
    const searchEl = sr.querySelector('[data-role="sc-pop-search"]');
    if (!listEl) return;

    const query = searchEl ? searchEl.value : st.query;
    st.query = query || '';
    if (clearSearchBtn) clearSearchBtn.hidden = !String(st.query).trim();

    const total = runtime.scLog.length;
    const sumVal = sumScPrice(runtime.scLog);
    if (countEl) countEl.textContent = total + ' 条';
    if (sumEl) {
      sumEl.hidden = sumVal <= 0;
      sumEl.textContent = '¥' + sumVal;
    }

    const filtered = filterScEntries(runtime.scLog, st.query);
    if (!filtered.length) {
      listEl.innerHTML = '<div class="blex-sc-empty">' +
        escapeHtml(total ? '没有匹配的 Super Chat 记录' : '当前房间暂无 Super Chat 记录，收到醒目留言后会自动按房间保存') +
        '</div>';
      return;
    }

    listEl.innerHTML = filtered.slice(0, 200).map((item, idx) => {
      const fullTime = formatFullTime(item.ts);
      const shortTime = formatScTimeShort(item.ts);
      const transHtml = item.messageTrans
        ? '<div class="blex-sc-trans">译：' + escapeHtml(item.messageTrans) + '</div>'
        : '';
      const atBtnHtml = item.uid
        ? '<button type="button" class="blex-sc-act" data-sc-act="at" data-sc-idx="' + idx + '">@TA</button>'
        : '';
      return '<article class="blex-sc-item" style="--sc-color:' + escapeHtml(item.color) + '">' +
        '<div class="blex-sc-item-top">' +
        '<div class="blex-sc-sender">' +
        '<span class="blex-sc-uname" title="' + escapeHtml(item.uname) + '">' + escapeHtml(item.uname) + '</span>' +
        (item.uid ? '<span class="blex-sc-uid">UID ' + escapeHtml(item.uid) + '</span>' : '') +
        '</div>' +
        '<span class="blex-sc-price">¥' + escapeHtml(item.price) + '</span>' +
        '</div>' +
        '<div class="blex-sc-msg">' + escapeHtml(item.message) + '</div>' +
        transHtml +
        '<div class="blex-sc-item-foot">' +
        '<span class="blex-sc-time" title="原始发送时间：' + escapeHtml(fullTime) + '">' + escapeHtml(shortTime) + '</span>' +
        '<div class="blex-sc-item-acts">' +
        '<button type="button" class="blex-sc-act" data-sc-act="copy" data-sc-idx="' + idx + '">复制</button>' +
        atBtnHtml +
        '</div>' +
        '</div>' +
        '</article>';
    }).join('') + (filtered.length > 200
      ? '<div class="blex-sc-empty">浮层仅展示前 200 条，请点击右上角「宽屏」查看全部 ' + filtered.length + ' 条</div>'
      : '');
  }

  function refreshScPopoverIfOpen() {
    if (runtime.scPopoverState.open) renderScPopoverContent();
  }

  function openScPopover(btn) {
    closeScPopover();
    closeMemePicker();
    const target = resolveToastMountTarget();
    if (!target || !target.container || !target.doc) return;
    const { container, doc: mountDoc } = target;

    const host = mountDoc.createElement('div');
    host.id = 'blex-sc-popover-host';
    host.style.cssText = 'position:fixed;inset:0;width:0;height:0;z-index:2147483647;pointer-events:none;visibility:visible!important;';
    const sr = host.attachShadow({ mode: 'open' });
    sr.innerHTML =
      '<style>:host{all:initial;font-family:-apple-system,BlinkMacSystemFont,"PingFang SC","Hiragino Sans GB","Microsoft YaHei","Segoe UI",sans-serif;color:#18191c}*,*::before,*::after{box-sizing:border-box}button,input{font:inherit;color:inherit}[hidden]{display:none!important}' +
      buildScPopoverCss() +
      '</style>' +
      '<div class="blex-sc-card" role="dialog" aria-label="Super Chat 历史">' +
      '<div class="blex-sc-head">' +
      '<div class="blex-sc-title-wrap">' +
      '<span class="blex-sc-title">Super Chat 历史</span>' +
      '<span class="blex-sc-pill" data-role="sc-pop-count">0 条</span>' +
      '<span class="blex-sc-pill is-sum" data-role="sc-pop-sum" hidden>¥0</span>' +
      '</div>' +
      '<div class="blex-sc-head-acts">' +
      '<button type="button" class="blex-sc-text-btn" data-act="open-tab" title="在设置窗宽屏查看与设置上限">宽屏</button>' +
      '<button type="button" class="blex-sc-icon-btn" data-act="sync" title="同步当前进行中的 Super Chat">' + UI_ICONS.reconnect + '</button>' +
      '<button type="button" class="blex-sc-text-btn is-danger" data-act="clear" title="清空当前房间 SC 历史">清空</button>' +
      '<button type="button" class="blex-sc-icon-btn" data-act="close" title="关闭 (Esc)">' + UI_ICONS.close + '</button>' +
      '</div></div>' +
      '<div class="blex-sc-search-wrap">' +
      '<div class="blex-sc-search-box">' +
      '<input type="text" class="blex-sc-search" data-role="sc-pop-search" placeholder="搜索发送人、UID 或留言内容..." autocomplete="off" spellcheck="false">' +
      '<button type="button" class="blex-sc-clear" data-act="clear-search" title="清空搜索" hidden>×</button>' +
      '</div></div>' +
      '<div class="blex-sc-list" data-role="sc-pop-list"></div>' +
      '</div>';

    container.appendChild(host);
    const st = runtime.scPopoverState;
    st.host = host;
    st.btn = btn;
    st.open = true;
    st.query = '';
    if (btn) btn.classList.add('is-open');

    const card = sr.querySelector('.blex-sc-card');
    const searchEl = sr.querySelector('[data-role="sc-pop-search"]');
    const listEl = sr.querySelector('[data-role="sc-pop-list"]');
    const syncBtn = sr.querySelector('[data-act="sync"]');
    const clearBtn = sr.querySelector('[data-act="clear"]');

    searchEl.addEventListener('input', () => {
      st.query = searchEl.value;
      renderScPopoverContent();
    });
    searchEl.addEventListener('keydown', (event) => {
      if (event.key === 'Escape') {
        event.preventDefault();
        event.stopPropagation();
        closeScPopover();
      }
    });

    sr.addEventListener('click', async (event) => {
      const actEl = event.target.closest('[data-act]');
      if (actEl) {
        const act = actEl.dataset.act;
        if (act === 'close') { closeScPopover(); return; }
        if (act === 'clear-search') {
          searchEl.value = '';
          st.query = '';
          renderScPopoverContent();
          searchEl.focus();
          return;
        }
        if (act === 'open-tab') {
          closeScPopover();
          if (!runtime.panelRoot || !runtime.panelRoot.isConnected) {
            runtime.config.showPanelButton = true;
            createPanel();
          }
          openPanel();
          switchTab('sc', true);
          return;
        }
        if (act === 'sync') {
          if (syncBtn) syncBtn.classList.add('is-spin');
          const res = await fetchActiveSuperChats(true);
          if (syncBtn && syncBtn.isConnected) syncBtn.classList.remove('is-spin');
          setStatus(res.ok ? ('SC 同步完成：拉取 ' + res.fetched + ' 条，新增 ' + res.added + ' 条') : 'SC 同步失败', res.ok ? 'ok' : 'warn');
          return;
        }
        if (act === 'clear') {
          if (!runtime.scLog.length) {
            setStatus('当前房间暂无 Super Chat 记录');
            return;
          }
          if (Date.now() < st.clearArmedUntil) {
            clearTimeout(st.clearArmTimer);
            st.clearArmTimer = 0;
            st.clearArmedUntil = 0;
            if (clearBtn) { clearBtn.textContent = '清空'; clearBtn.classList.remove('is-armed'); }
            clearScLog();
            return;
          }
          st.clearArmedUntil = Date.now() + 3500;
          if (clearBtn) { clearBtn.textContent = '确认清空'; clearBtn.classList.add('is-armed'); }
          clearTimeout(st.clearArmTimer);
          st.clearArmTimer = setTimeout(() => {
            st.clearArmedUntil = 0;
            if (clearBtn && clearBtn.isConnected) { clearBtn.textContent = '清空'; clearBtn.classList.remove('is-armed'); }
          }, 3500);
          return;
        }
      }

      const itemBtn = event.target.closest('[data-sc-act]');
      if (!itemBtn) return;
      const scAct = itemBtn.dataset.scAct;
      const idx = Number(itemBtn.dataset.scIdx);
      const filtered = filterScEntries(runtime.scLog, st.query);
      const item = filtered[idx];
      if (!item) return;
      if (scAct === 'copy') {
        const ok = await copyText(item.message);
        setStatus(ok ? '已复制 SC 内容' : '复制失败', ok ? 'ok' : 'err');
      } else if (scAct === 'at') {
        if (atScSender(item.uid, item.uname, item.isMystery)) closeScPopover();
      }
    });

    const onOutsideMouseDown = (event) => {
      const path = typeof event.composedPath === 'function' ? event.composedPath() : [];
      if (event.target === host || path.includes(host)) return;
      if (btn && (event.target === btn || btn.contains(event.target) || path.includes(btn))) return;
      closeScPopover();
    };
    const onReposition = () => {
      if (!btn || !btn.isConnected) { closeScPopover(); return; }
      positionScPopover(card, btn, mountDoc);
    };

    const docs = accessibleDocs();
    for (let i = 0; i < docs.length; i += 1) {
      try { docs[i].addEventListener('mousedown', onOutsideMouseDown, true); } catch (error) { /* ignore */ }
    }
    const mountWin = mountDoc.defaultView || window;
    mountWin.addEventListener('resize', onReposition, true);
    mountWin.addEventListener('scroll', onReposition, true);
    if (btn && btn.ownerDocument && btn.ownerDocument.defaultView && btn.ownerDocument.defaultView !== mountWin) {
      btn.ownerDocument.defaultView.addEventListener('resize', onReposition, true);
      btn.ownerDocument.defaultView.addEventListener('scroll', onReposition, true);
    }

    st.cleanup = () => {
      for (let i = 0; i < docs.length; i += 1) {
        try { docs[i].removeEventListener('mousedown', onOutsideMouseDown, true); } catch (error) { /* ignore */ }
      }
      try { mountWin.removeEventListener('resize', onReposition, true); } catch (error) { /* ignore */ }
      try { mountWin.removeEventListener('scroll', onReposition, true); } catch (error) { /* ignore */ }
      if (btn && btn.ownerDocument && btn.ownerDocument.defaultView && btn.ownerDocument.defaultView !== mountWin) {
        try { btn.ownerDocument.defaultView.removeEventListener('resize', onReposition, true); } catch (error) { /* ignore */ }
        try { btn.ownerDocument.defaultView.removeEventListener('scroll', onReposition, true); } catch (error) { /* ignore */ }
      }
    };

    renderScPopoverContent();
    requestAnimationFrame(() => {
      positionScPopover(card, btn, mountDoc);
    });
  }

  function toggleScPopover(btn) {
    const st = runtime.scPopoverState;
    if (st.open && st.btn === btn) {
      closeScPopover();
      return;
    }
    openScPopover(btn);
  }

  function renderScLog() {
    updatePanelMeta();
    const cacheInfo = panelQuery('[data-role="sc-cache-info"]');
    if (cacheInfo) {
      cacheInfo.textContent = '按房间缓存 · 已存 ' + runtime.scLog.length + ' / ' + getScLogMaxItems() + ' 条';
    }
    const metaRoom = panelQuery('[data-role="sc-meta-room"]');
    if (metaRoom) metaRoom.textContent = runtime.roomId ? String(runtime.roomId) : '未识别';
    const metaCount = panelQuery('[data-role="sc-meta-count"]');
    if (metaCount) metaCount.textContent = runtime.scLog.length + ' 条';
    const metaSum = panelQuery('[data-role="sc-meta-sum"]');
    if (metaSum) metaSum.textContent = '¥' + sumScPrice(runtime.scLog);

    const box = panelQuery('#blex-sc-log');
    if (!box) return;
    const filtered = filterScEntries(runtime.scLog, runtime.scSearchQuery);
    if (!filtered.length) {
      const msg = runtime.scLog.length
        ? '当前搜索条件下暂无匹配的 Super Chat 记录'
        : '当前直播间暂无 Super Chat 记录。收到醒目留言后会自动按房间持久化保存，也可点击「同步」拉取当前展示中的 SC。';
      box.innerHTML = '<div class="blex-log-empty">' + escapeHtml(msg) + '</div>';
      return;
    }

    box.innerHTML = filtered.map((item, idx) => {
      const fullTime = formatFullTime(item.ts);
      const transHtml = item.messageTrans
        ? '<div class="blex-sch-row-trans">译：' + escapeHtml(item.messageTrans) + '</div>'
        : '';
      const atBtnHtml = item.uid
        ? '<button type="button" class="blex-sch-row-btn" data-sc-panel-act="at" data-sc-panel-idx="' + idx + '">@TA</button>'
        : '';
      return '<article class="blex-sch-row" style="--sc-color:' + escapeHtml(item.color) + '">' +
        '<div class="blex-sch-row-head">' +
        '<div class="blex-sch-row-user">' +
        '<strong class="blex-sch-row-uname">' + escapeHtml(item.uname) + '</strong>' +
        (item.uid ? '<span class="blex-sch-row-uid">UID ' + escapeHtml(item.uid) + '</span>' : '') +
        '<span class="blex-sch-row-time" title="原始发送时间">' + escapeHtml(fullTime) + '</span>' +
        '</div>' +
        '<div class="blex-sch-row-right">' +
        '<span class="blex-sch-row-price">¥' + escapeHtml(item.price) + '</span>' +
        '<button type="button" class="blex-sch-row-btn" data-sc-panel-act="copy" data-sc-panel-idx="' + idx + '">复制</button>' +
        atBtnHtml +
        '</div>' +
        '</div>' +
        '<div class="blex-sch-row-msg">' + escapeHtml(item.message) + '</div>' +
        transHtml +
        '</article>';
    }).join('');
  }

  function scanChatInputEnhancers() {
    if (!isTopFrame()) return;
    syncSidebarDock();
    const docs = accessibleDocs();
    for (let i = 0; i < docs.length; i += 1) {
      const doc = docs[i];
      try {
        const panel = doc.querySelector('#chat-control-panel-vm');
        const vm = panel && (panel.__vue__ || (panel.wrappedJSObject && panel.wrappedJSObject.__vue__));
        if (vm) {
          patchChatControlVm(vm);
          attachSuperChatStoreWatcher(vm);
        }
        if (panel) {
          bindSendButtonSplitInterceptor(panel, vm);
          installMemePickerButton(panel, vm);
        }
        installScAnchorButton(doc);
        const ta = (panel && panel.querySelector('textarea.chat-input')) || doc.querySelector('textarea.chat-input');
        if (ta) enhanceDanmakuInputElement(ta, vm);
        const allInputs = doc.querySelectorAll(DANMAKU_INPUT_SELECTOR);
        for (let j = 0; j < allInputs.length; j += 1) {
          const inp = allInputs[j];
          if (inp === ta || !isDanmakuInputElement(inp)) continue;
          const ownPanel = inp.closest && inp.closest('#chat-control-panel-vm');
          const ownVm = ownPanel === panel ? vm : ((ownPanel && (ownPanel.__vue__ || (ownPanel.wrappedJSObject && ownPanel.wrappedJSObject.__vue__))) || null);
          enhanceDanmakuInputElement(inp, ownVm);
        }
      } catch (error) { /* ignore */ }
    }
  }

  function refreshAllInputEnhancers() {
    if (!isTopFrame()) return;
    scanChatInputEnhancers();
    const inputs = collectDanmakuInputs();
    for (let i = 0; i < inputs.length; i += 1) {
      const ctrl = runtime.inputEnhancers.get(inputs[i]);
      if (ctrl && typeof ctrl.refresh === 'function') ctrl.refresh();
    }
  }

  function installChatInputEnhancer() {
    if (!isTopFrame()) return;
    scanChatInputEnhancers();
    clearInterval(runtime.inputWatcherTimer);
    let tries = 0;
    runtime.inputWatcherTimer = setInterval(() => {
      scanChatInputEnhancers();
      if (++tries >= 20) {
        clearInterval(runtime.inputWatcherTimer);
        runtime.inputWatcherTimer = 0;
      }
    }, 1000);
  }

  // ---------------------------------------------------------------- 超长弹幕分批串行发送 + 失败手动编辑确认框
  function isSplitBatchActive() {
    return !!(runtime.batchRunning || runtime.batchQueue.length || runtime.batchPopconfirmEl);
  }

  function getSplitIntervalMs() {
    const sec = Number(runtime.config.splitSendIntervalSeconds);
    const clamped = Number.isFinite(sec) && sec > 0 ? clamp(sec, 0.8, 10) : DEFAULT_SPLIT_INTERVAL_SEC;
    return Math.round(clamped * 1000);
  }

  function notifyBatchSegmentConfirmed(logId, text) {
    const w = runtime.batchConfirmWaiter;
    if (!w) return;
    if ((logId && w.logId === logId) || (!logId && text && normalizeText(text) === w.text)) {
      w.resolve({ ok: true });
    }
  }

  function waitForBatchSegmentConfirmation(logId, text, sentAt) {
    const existingEntry = findSendLog(logId);
    if (existingEntry && existingEntry.echoed) return Promise.resolve({ ok: true });
    return new Promise((resolve) => {
      let done = false;
      const timers = [];
      const finish = (result) => {
        if (done) return;
        done = true;
        timers.forEach(clearTimeout);
        if (runtime.batchConfirmWaiter && runtime.batchConfirmWaiter.logId === logId) {
          runtime.batchConfirmWaiter = null;
        }
        resolve(result);
      };

      runtime.batchConfirmWaiter = { logId: logId, text: normalizeText(text), resolve: finish };

      const confirmSuccess = () => {
        const entry = findSendLog(logId);
        if (entry && !entry.echoed) {
          entry.echoed = true;
          entry.echoedAt = Date.now();
          if (entry.api === 'noreflow') entry.api = 'ok';
          entry.apiMessage = '';
          saveSendLogForCurrentRoom();
          renderSendLog();
        }
        clearTextFailed(text, '');
        finish({ ok: true });
      };

      // 周期检查页面原生服务端确认行，回流一到立即结束等待
      [600, 1400, 2400, 3200].forEach((ms) => {
        timers.push(setTimeout(() => {
          if (done) return;
          const entry = findSendLog(logId);
          if (entry && entry.echoed) { finish({ ok: true }); return; }
          if (nativeEchoRow(text, sentAt, '')) confirmSuccess();
        }, ms));
      });

      // 4 秒兜底核对服务端 gethistory
      timers.push(setTimeout(async () => {
        if (done) return;
        const entry = findSendLog(logId);
        if (entry && entry.echoed) { finish({ ok: true }); return; }
        if (nativeEchoRow(text, sentAt, '')) { confirmSuccess(); return; }
        const ok = await checkSentOnServer(text, sentAt, '');
        if (done) return;
        const freshEntry = findSendLog(logId);
        if (ok || nativeEchoRow(text, sentAt, '') || (freshEntry && freshEntry.echoed)) {
          confirmSuccess();
          return;
        }
        if (freshEntry) {
          freshEntry.api = 'noreflow';
          freshEntry.apiMessage = '服务端无记录';
          saveSendLogForCurrentRoom();
          renderSendLog();
        }
        markTextFailed(text, '');
        finish({ ok: false, reason: '服务端无记录' });
      }, SEND_VERIFY_DELAY_MS));
    });
  }

  function removeBatchProgressEl() {
    if (runtime.batchProgressEl) {
      try { runtime.batchProgressEl.remove(); } catch (error) { /* ignore */ }
      runtime.batchProgressEl = null;
    }
    const stack = getToastStack();
    if (stack && !stack.children.length) stopToastPositionWatchers();
  }

  function renderBatchProgress(current, total, extraNote) {
    const stack = getToastStack();
    if (!stack) return;
    let el = runtime.batchProgressEl;
    if (!el || !el.isConnected) {
      const doc = stack.ownerDocument || document;
      el = doc.createElement('div');
      el.className = 'blex-batch-bar';
      el.setAttribute('role', 'status');
      el.innerHTML =
        '<span class="blex-spin"></span>' +
        '<span class="blex-batch-text"></span>' +
        '<button type="button" class="blex-batch-stop">停止</button>';
      const stopBtn = el.querySelector('.blex-batch-stop');
      if (stopBtn) {
        stopBtn.addEventListener('click', (event) => {
          event.preventDefault();
          event.stopPropagation();
          abortAllSplitBatches('已手动停止剩余分段发送');
        });
      }
      stack.appendChild(el);
      runtime.batchProgressEl = el;
    }
    const queuedMore = runtime.batchQueue.reduce((sum, j) => sum + Math.max(0, j.segments.length - j.cursor), 0);
    const labelEl = el.querySelector('.blex-batch-text');
    if (labelEl) {
      let msg = '分批发送中 ' + current + '/' + total;
      if (queuedMore > 0) msg += '（另有 ' + queuedMore + ' 段排队）';
      if (extraNote) msg += ' · ' + extraNote;
      labelEl.textContent = msg;
    }
    positionToastStack(stack);
    ensureToastPositionWatchers(stack);
    requestAnimationFrame(() => positionToastStack(stack));
  }

  function closeBatchPopconfirm(resolution) {
    const el = runtime.batchPopconfirmEl;
    if (!el) return;
    runtime.batchPopconfirmEl = null;
    const resolver = el.__blexResolve;
    el.__blexResolve = null;
    try { el.remove(); } catch (error) { /* ignore */ }
    const stack = getToastStack();
    if (stack && !stack.children.length) stopToastPositionWatchers();
    if (typeof resolver === 'function') resolver(resolution || { action: 'abort' });
  }

  function abortAllSplitBatches(statusMsg) {
    runtime.batchCancelled = true;
    runtime.batchQueue.length = 0;
    if (runtime.batchConfirmWaiter && typeof runtime.batchConfirmWaiter.resolve === 'function') {
      runtime.batchConfirmWaiter.resolve({ ok: false, aborted: true, reason: '已中止' });
    }
    closeBatchPopconfirm({ action: 'abort' });
    removeBatchProgressEl();
    if (statusMsg) setStatus(statusMsg, 'warn');
  }

  function showBatchFailPopconfirm(ctx) {
    return new Promise((resolve) => {
      closeBatchPopconfirm({ action: 'abort' });
      removeBatchProgressEl();

      const stack = getToastStack();
      if (!stack) { resolve({ action: 'abort' }); return; }
      const doc = stack.ownerDocument || document;
      const roomLimit = getRoomDanmakuUnitLimit();

      const pop = doc.createElement('div');
      pop.className = 'blex-popconfirm';
      pop.setAttribute('role', 'dialog');
      pop.setAttribute('aria-label', '分段弹幕发送确认');

      const titleText = '第 ' + ctx.segIndex + '/' + ctx.total + ' 段未发出' + (ctx.reason ? ' · ' + ctx.reason : '');
      pop.innerHTML =
        '<div class="blex-pop-head">' +
          '<span class="blex-pop-ico">' + UI_ICONS.alert + '</span>' +
          '<strong class="blex-pop-title">' + escapeHtml(titleText) + '</strong>' +
          '<button type="button" class="blex-toast-x" data-pop-act="abort" title="中止剩余分段" aria-label="中止剩余">' + UI_ICONS.close + '</button>' +
        '</div>' +
        '<div class="blex-pop-orig" title="' + escapeHtml(ctx.text) + '">原段：<s>' + escapeHtml(ctx.text) + '</s></div>' +
        '<div class="blex-pop-edit-wrap">' +
          '<div class="blex-pop-edit-head">' +
            '<span class="blex-pop-edit-label">修改本段后重发（Ctrl+Enter 确认）</span>' +
            '<span class="blex-pop-units" data-role="pop-units">0 / ' + roomLimit + ' 单位</span>' +
          '</div>' +
          '<textarea class="blex-pop-ta" rows="2" placeholder="编辑待重发弹幕…"></textarea>' +
        '</div>' +
        '<div class="blex-pop-msg" data-role="pop-msg" hidden></div>' +
        '<div class="blex-pop-actions">' +
          '<button type="button" class="blex-pop-btn blex-pop-btn-primary" data-pop-act="send">' + UI_ICONS.send + '<span>重发本段</span></button>' +
          '<button type="button" class="blex-pop-btn blex-pop-btn-ghost" data-pop-act="skip">跳过本段</button>' +
          '<button type="button" class="blex-pop-btn blex-pop-btn-danger" data-pop-act="abort">中止剩余</button>' +
        '</div>';

      const ta = pop.querySelector('.blex-pop-ta');
      const unitsEl = pop.querySelector('[data-role="pop-units"]');
      const msgEl = pop.querySelector('[data-role="pop-msg"]');
      const sendBtn = pop.querySelector('[data-pop-act="send"]');
      let alive = true;

      if (ta) ta.value = ctx.text || '';

      const updateUnits = () => {
        if (!ta || !unitsEl) return;
        const u = danmakuUnits(normalizeText(ta.value));
        unitsEl.textContent = u + ' / ' + roomLimit + ' 单位';
        unitsEl.classList.toggle('is-over', u > roomLimit);
        if (sendBtn) sendBtn.disabled = !normalizeText(ta.value) || u > roomLimit;
      };

      const setPopMsg = (text, tone) => {
        if (!msgEl) return;
        if (!text) {
          msgEl.hidden = true;
          msgEl.textContent = '';
          msgEl.dataset.tone = '';
          return;
        }
        msgEl.hidden = false;
        msgEl.dataset.tone = tone || 'info';
        msgEl.textContent = text;
        requestAnimationFrame(() => positionToastStack(stack));
      };

      const finish = (decision) => {
        if (!alive) return;
        alive = false;
        closeBatchPopconfirm(decision);
      };

      pop.__blexResolve = (decision) => {
        alive = false;
        resolve(decision);
      };

      if (ta) {
        ta.addEventListener('input', () => {
          setPopMsg('', '');
          updateUnits();
        });
        ta.addEventListener('keydown', (event) => {
          event.stopPropagation();
          if (event.key === 'Enter' && (event.ctrlKey || event.metaKey)) {
            event.preventDefault();
            if (sendBtn && !sendBtn.disabled) sendBtn.click();
          }
        });
      }

      pop.addEventListener('click', (event) => {
        const btn = event.target && event.target.closest && event.target.closest('[data-pop-act]');
        if (!btn) return;
        event.preventDefault();
        event.stopPropagation();
        const act = btn.dataset.popAct;
        if (act === 'send') {
          const nextText = normalizeText(ta ? ta.value : '');
          if (!nextText) { setPopMsg('发送内容不能为空', 'err'); return; }
          if (danmakuUnits(nextText) > roomLimit) { setPopMsg('内容超出房间单条字数上限，请精简后再发', 'err'); return; }
          finish({ action: 'send', text: nextText });
        } else if (act === 'skip') {
          finish({ action: 'skip' });
        } else if (act === 'abort') {
          finish({ action: 'abort' });
        }
      });

      stack.appendChild(pop);
      runtime.batchPopconfirmEl = pop;
      positionToastStack(stack);
      ensureToastPositionWatchers(stack);
      requestAnimationFrame(() => {
        positionToastStack(stack);
        pop.classList.add('is-show');
        if (ta) { try { ta.focus(); } catch (error) { /* ignore */ } }
      });

      updateUnits();
    });
  }

  async function sendAndConfirmBatchSegment(seg, jobIndex, jobTotal) {
    let retry10030 = 0;
    let retry10031 = 0;
    let entry = null;

    while (!runtime.batchCancelled) {
      const wait = Math.max(0, getSplitIntervalMs() - (Date.now() - runtime.batchLastSentAt));
      if (wait > 0) await sleep(wait);
      if (runtime.batchCancelled) return { ok: false, aborted: true, reason: '已中止' };

      if (!entry) {
        entry = createSendLog(seg.text, 'split');
      }
      entry.text = seg.text;
      entry.api = 'pending';
      entry.apiMessage = '';
      entry.at = Date.now();
      saveSendLogForCurrentRoom();
      renderSendLog();

      const extra = { mode: seg.mode || 1 };
      if (seg.replyMeta && seg.replyMeta.replyMid) {
        extra.replyMid = seg.replyMeta.replyMid;
        extra.replyAttr = seg.replyMeta.replyAttr || 0;
        extra.replayDmid = seg.replyMeta.replayDmid || '';
      }

      const res = await apiSend(seg.text, seg.color, extra);
      runtime.batchLastSentAt = Date.now();
      if (runtime.batchCancelled) return { ok: false, aborted: true, reason: '已中止' };

      if (!res.ok) {
        if (res.code === 10030 && retry10030 < 2) {
          retry10030 += 1;
          entry.api = 'pending';
          entry.apiMessage = '频率受限，重试中';
          renderSendLog();
          if (jobTotal > 1) renderBatchProgress(jobIndex, jobTotal, '频率受限，2秒后重试');
          await sleep(2000);
          continue;
        }
        if (res.code === 10031 && retry10031 < 1) {
          retry10031 += 1;
          entry.api = 'pending';
          entry.apiMessage = '重复冷却，重试中';
          renderSendLog();
          if (jobTotal > 1) renderBatchProgress(jobIndex, jobTotal, '同内容冷却，5.5秒后重试');
          await sleep(5500);
          continue;
        }
        const failMsg = res.message || (res.code != null ? ('code ' + res.code) : '发送失败');
        entry.api = 'fail';
        entry.apiMessage = failMsg;
        saveSendLogForCurrentRoom();
        renderSendLog();
        markTextFailed(seg.text, '');
        return { ok: false, reason: failMsg };
      }

      entry.api = 'ok';
      entry.apiMessage = '';
      saveSendLogForCurrentRoom();
      renderSendLog();
      if (jobTotal > 1) renderBatchProgress(jobIndex, jobTotal, '等待回流确认');

      const confirmRes = await waitForBatchSegmentConfirmation(entry.id, seg.text, entry.at);
      return confirmRes;
    }

    return { ok: false, aborted: true, reason: '已中止' };
  }

  function enqueueSplitBatch(segments, meta) {
    if (!isTopFrame()) {
      const b = topBridge();
      if (b && b.enqueueSplitBatch) {
        try { b.enqueueSplitBatch(segments, meta); return; } catch (error) { /* fallback */ }
      }
    }
    if (!Array.isArray(segments) || !segments.length) return;
    const m = meta || {};
    const items = segments.map((s, idx) => ({
      text: normalizeText(typeof s === 'string' ? s : s.text),
      replyMeta: (idx === 0 && m.replyMeta) ? m.replyMeta : null,
      color: m.color != null ? m.color : getOfficialDanmakuColor(),
      mode: m.mode || 1
    })).filter((s) => s.text);
    if (!items.length) return;

    runtime.batchQueue.push({
      id: ++runtime.batchJobSeq,
      segments: items,
      total: items.length,
      cursor: 0,
      isMulti: items.length > 1
    });
    if (!runtime.batchRunning) runSplitBatchLoop();
    else if (runtime.batchProgressEl) {
      // 更新排队数提示
      const curText = runtime.batchProgressEl.querySelector('.blex-batch-text');
      if (curText) curText.textContent = curText.textContent.replace(/（另有 \d+ 段排队）/, '') + '（另有 ' + runtime.batchQueue.reduce((a, j) => a + Math.max(0, j.segments.length - j.cursor), 0) + ' 段排队）';
    }
  }

  async function runSplitBatchLoop() {
    if (runtime.batchRunning) return;
    runtime.batchRunning = true;
    runtime.batchCancelled = false;

    try {
      while (runtime.batchQueue.length && !runtime.batchCancelled) {
        const job = runtime.batchQueue.shift();
        let sentCount = 0;
        let jobAborted = false;

        while (job.cursor < job.segments.length && !runtime.batchCancelled) {
          const seg = job.segments[job.cursor];

          while (!runtime.batchCancelled) {
            if (job.isMulti) renderBatchProgress(job.cursor + 1, job.total, '');
            const result = await sendAndConfirmBatchSegment(seg, job.cursor + 1, job.total);
            if (result.aborted || runtime.batchCancelled) { jobAborted = true; break; }
            if (result.ok) {
              sentCount += 1;
              job.cursor += 1;
              break;
            }

            // 单条排在批次后面的普通弹幕：走常规失败 Toast
            if (!job.isMulti) {
              showSendFailToast(seg.text, result.reason);
              setStatus('未发送成功：' + seg.text + (result.reason ? '（' + result.reason + '）' : ''), 'err');
              job.cursor += 1;
              break;
            }

            // 多段分批发送失败：暂停后续分段，弹出手动编辑确认框
            const decision = await showBatchFailPopconfirm({
              segIndex: job.cursor + 1,
              total: job.total,
              text: seg.text,
              reason: result.reason
            });

            if (decision.action === 'send' && decision.text) {
              seg.text = decision.text;
              continue;
            }
            if (decision.action === 'skip') {
              setStatus('已跳过第 ' + (job.cursor + 1) + '/' + job.total + ' 段', 'warn');
              job.cursor += 1;
              break;
            }
            // abort：中止本批次剩余分段
            jobAborted = true;
            job.cursor = job.segments.length;
            setStatus('已中止剩余分段发送', 'warn');
            break;
          }
        }

        if (job.isMulti && !runtime.batchCancelled && !jobAborted && sentCount > 0) {
          setStatus('分批发送完成：已确认 ' + sentCount + '/' + job.total + ' 段', 'ok');
        }
      }
    } catch (error) {
      logError('splitBatchLoop', error);
      setStatus('分批发送异常：' + (error && error.message ? error.message : '未知错误'), 'err');
    } finally {
      runtime.batchRunning = false;
      runtime.batchCancelled = false;
      removeBatchProgressEl();
    }
  }

  // ---------------------------------------------------------------- UI 模块（Shadow DOM + 可拖动吸附悬浮球 + 宽屏双栏浮动窗）
  function panelQuery(selector) {
    return runtime.panelShadow ? runtime.panelShadow.querySelector(selector) : null;
  }

  function panelQueryAll(selector) {
    return runtime.panelShadow ? Array.prototype.slice.call(runtime.panelShadow.querySelectorAll(selector)) : [];
  }

  function hexToIntColor(hex) {
    const m = String(hex || '').trim().match(/^#?([0-9a-fA-F]{6})$/);
    return m ? parseInt(m[1], 16) : 16777215;
  }

  function getViewportSize() {
    const w = document.documentElement.clientWidth || window.innerWidth || 1280;
    const h = document.documentElement.clientHeight || window.innerHeight || 720;
    return { w: Math.max(160, Math.round(w)), h: Math.max(160, Math.round(h)) };
  }

  function clampBoxToViewport(x, y, width, height, margin) {
    const vp = getViewportSize();
    const effMarginX = vp.w >= width + margin * 2 ? margin : Math.max(0, Math.floor((vp.w - width) / 2));
    const effMarginY = vp.h >= height + margin * 2 ? margin : Math.max(0, Math.floor((vp.h - height) / 2));
    const maxX = Math.max(effMarginX, vp.w - width - effMarginX);
    const maxY = Math.max(effMarginY, vp.h - height - effMarginY);
    return {
      x: Math.round(clamp(x, effMarginX, maxX)),
      y: Math.round(clamp(y, effMarginY, maxY)),
      minX: effMarginX,
      maxX: maxX,
      minY: effMarginY,
      maxY: maxY,
      vw: vp.w,
      vh: vp.h
    };
  }

  function createPanel() {
    if (!runtime.config.showPanelButton) return;
    // 脚本会被注入到主页面和 blanc iframe 两边（@match 同时匹配），
    // 悬浮球与设置窗只允许出现在顶层页面，否则会看到两份
    const mount = document.documentElement || document.body;
    if (!isTopFrame() || !mount) return;
    if (runtime.panelRoot && runtime.panelRoot.isConnected) return;

    // 清理旧实例残留根节点
    document.querySelectorAll('#blex-panel-root').forEach((el) => {
      if (el !== runtime.panelRoot) el.remove();
    });
    if (document.querySelector('#blex-panel-root')) return;

    // 挂载到 <html>（而非 <body>）：B 站活动壳直播间（如 /7777）网页全屏时会把 body 的直接子节点全部设成 visibility:hidden
    const root = document.createElement('div');
    root.id = 'blex-panel-root';
    root.style.cssText = 'position:fixed;top:0;left:0;width:0;height:0;z-index:2147483647;pointer-events:none;visibility:visible!important;';
    const shadow = root.attachShadow({ mode: 'open' });
    shadow.innerHTML = '<style>' + buildShadowCss() + '</style>' + buildPanelTemplate(runtime.config);
    mount.appendChild(root);

    runtime.panelRoot = root;
    runtime.panelShadow = shadow;
    runtime.togglePanel = togglePanel;
    runtime.resetUiPositions = resetUiPositions;

    bindPanelEvents(shadow);
    bindFabDrag(shadow.querySelector('.blex-fab-dock'), shadow.querySelector('.blex-drag-shield'));
    bindPanelDrag(shadow.querySelector('.blex-win-head'), shadow.querySelector('.blex-win'), shadow.querySelector('.blex-drag-shield'));
    installViewportGuard();

    applyFabPosition({ animate: false });
    syncSidebarDock();
    switchTab(runtime.config.activeTab || 'play', false);
    syncPanelFromConfig(true);
    updateDirtyState();
    renderSendLog();
    renderScLog();
    updatePanelMeta();
  }

  function isElementActuallyVisible(el) {
    if (!el || !el.isConnected) return false;
    try {
      const cs = getComputedStyle(el);
      if (cs.display === 'none' || cs.visibility === 'hidden' || Number(cs.opacity) === 0) return false;
      const r = el.getBoundingClientRect();
      return r.width > 0 && r.height > 0;
    } catch (error) { return false; }
  }

  function syncSidebarDock() {
    if (!isTopFrame() || !runtime.config.showPanelButton) return;
    const dock = panelQuery('.blex-fab-dock');
    const cntr = document.querySelector('#sidebar-vm .side-bar-cntr');
    const hasNativeBtns = Boolean(cntr && cntr.querySelector('.side-bar-btn:not(.blex-sidebar-btn)'));

    let btn = (cntr && cntr.querySelector('.blex-sidebar-btn[data-blex-dock="panel"]')) || null;
    if (cntr && hasNativeBtns) {
      cntr.classList.add('blex-has-dock');
      const topBtn = cntr.querySelector('[data-upgrade-intro="Top"]');
      if (!btn) {
        btn = document.createElement('div');
        btn.className = 'side-bar-btn blex-sidebar-btn';
        btn.setAttribute('data-blex-dock', 'panel');
        btn.setAttribute('role', 'button');
        btn.setAttribute('tabindex', '0');
        btn.title = '哔哩哔哩直播间助手';
        btn.setAttribute('aria-label', '打开哔哩哔哩直播间助手');
        btn.setAttribute('aria-expanded', isPanelOpen() ? 'true' : 'false');
        btn.innerHTML =
          '<div class="blex-sidebar-btn-cntr">' +
          '<span class="blex-sidebar-icon">' +
          '<svg viewBox="0 0 24 24" aria-hidden="true">' +
          '<path d="M7.5 4.5 10 7m6.5-2.5L14 7" fill="none" stroke="currentColor" stroke-width="1.9" stroke-linecap="round" stroke-linejoin="round"/>' +
          '<rect x="3.5" y="7" width="17" height="12.5" rx="3.2" fill="rgba(22,163,74,.16)" stroke="currentColor" stroke-width="1.9" stroke-linejoin="round"/>' +
          '<path d="M9.5 12v2.5m5-2.5v2.5" fill="none" stroke="currentColor" stroke-width="1.9" stroke-linecap="round"/>' +
          '</svg>' +
          '</span>' +
          '<p class="blex-sidebar-text">助手</p>' +
          '</div>';
        btn.addEventListener('click', (event) => {
          event.preventDefault();
          event.stopPropagation();
          togglePanel();
        });
        btn.addEventListener('keydown', (event) => {
          if (event.key === 'Enter' || event.key === ' ') {
            event.preventDefault();
            togglePanel();
          }
        });
        if (topBtn && topBtn.parentNode === cntr) cntr.insertBefore(btn, topBtn);
        else cntr.appendChild(btn);
      }
      runtime.sidebarDockBtn = btn;
      const open = isPanelOpen();
      btn.classList.toggle('is-open', open);
      btn.setAttribute('aria-expanded', open ? 'true' : 'false');
    } else {
      runtime.sidebarDockBtn = null;
    }

    if (dock) {
      const wasDocked = dock.classList.contains('is-docked');
      const dockVisible = Boolean(btn && btn.isConnected && !isFullscreenLike() && isElementActuallyVisible(cntr) && isElementActuallyVisible(btn));
      dock.classList.toggle('is-docked', dockVisible);
      if (wasDocked && !dockVisible) {
        applyFabPosition({ animate: false });
      }
    }
  }

  function applyFabPosition(opts) {
    const dock = panelQuery('.blex-fab-dock');
    if (!dock) return;
    const animate = !!(opts && opts.animate);
    const w = dock.offsetWidth || 46;
    const h = dock.offsetHeight || 46;
    const bounds = clampBoxToViewport(0, 0, w, h, FAB_MARGIN);
    const side = runtime.config.fabSide === 'left' ? 'left' : 'right';
    const ratio = clamp(Number(runtime.config.fabYRatio), 0, 1);
    const targetX = side === 'left' ? bounds.minX : bounds.maxX;
    const targetY = Math.round(bounds.minY + ratio * (bounds.maxY - bounds.minY));
    const clamped = clampBoxToViewport(targetX, targetY, w, h, FAB_MARGIN);

    uiState.fabX = clamped.x;
    uiState.fabY = clamped.y;
    dock.dataset.side = side;

    clearTimeout(uiState.snapTimer);
    if (animate) {
      dock.classList.add('is-snapping');
      uiState.snapTimer = setTimeout(() => { dock.classList.remove('is-snapping'); }, 280);
    } else {
      dock.classList.remove('is-snapping');
    }
    dock.style.transform = 'translate3d(' + clamped.x + 'px,' + clamped.y + 'px,0)';
  }

  function applyPanelPosition(opts) {
    const win = panelQuery('.blex-win');
    if (!win || win.hidden) return;
    const animate = !!(opts && opts.animate);
    const w = win.offsetWidth || 660;
    const h = win.offsetHeight || 548;
    const bounds = clampBoxToViewport(0, 0, w, h, WIN_MARGIN);

    let targetX;
    let targetY;
    if (runtime.config.panelXRatio === null || runtime.config.panelYRatio === null) {
      targetX = Math.round((bounds.vw - w) / 2);
      targetY = Math.round((bounds.vh - h) / 2);
    } else {
      targetX = Math.round(bounds.minX + clamp(Number(runtime.config.panelXRatio), 0, 1) * (bounds.maxX - bounds.minX));
      targetY = Math.round(bounds.minY + clamp(Number(runtime.config.panelYRatio), 0, 1) * (bounds.maxY - bounds.minY));
    }

    const clamped = clampBoxToViewport(targetX, targetY, w, h, WIN_MARGIN);
    uiState.panelX = clamped.x;
    uiState.panelY = clamped.y;

    if (animate) {
      win.classList.add('is-repositioning');
      setTimeout(() => { win.classList.remove('is-repositioning'); }, 240);
    } else {
      win.classList.remove('is-repositioning');
    }
    win.style.transform = 'translate3d(' + clamped.x + 'px,' + clamped.y + 'px,0)';
  }

  function bindFabDrag(dock, shield) {
    if (!dock) return;
    let pointerId = null;
    let startX = 0;
    let startY = 0;
    let origX = 0;
    let origY = 0;
    let dragging = false;

    const onMove = (event) => {
      if (pointerId === null || event.pointerId !== pointerId) return;
      const dx = event.clientX - startX;
      const dy = event.clientY - startY;
      if (!dragging) {
        if (Math.hypot(dx, dy) < DRAG_THRESHOLD) return;
        dragging = true;
        try { dock.setPointerCapture(pointerId); } catch (error) { /* ignore */ }
        dock.classList.remove('is-snapping');
        dock.classList.add('is-dragging');
        if (shield) shield.hidden = false;
      }
      event.preventDefault();
      const w = dock.offsetWidth || 46;
      const h = dock.offsetHeight || 46;
      const next = clampBoxToViewport(origX + dx, origY + dy, w, h, FAB_MARGIN);
      uiState.fabX = next.x;
      uiState.fabY = next.y;
      dock.style.transform = 'translate3d(' + next.x + 'px,' + next.y + 'px,0)';
    };

    const finishDrag = (event) => {
      if (pointerId === null) return;
      if (event && event.pointerId != null && event.pointerId !== pointerId) return;
      const activeId = pointerId;
      pointerId = null;

      window.removeEventListener('pointermove', onMove, true);
      window.removeEventListener('pointerup', finishDrag, true);
      window.removeEventListener('pointercancel', finishDrag, true);
      window.removeEventListener('blur', finishDrag);
      try { if (dock.hasPointerCapture && dock.hasPointerCapture(activeId)) dock.releasePointerCapture(activeId); } catch (error) { /* ignore */ }

      if (shield) shield.hidden = true;
      dock.classList.remove('is-dragging');

      if (!dragging) return;
      dragging = false;
      uiState.suppressFabClickUntil = Date.now() + 260;

      const w = dock.offsetWidth || 46;
      const h = dock.offsetHeight || 46;
      const bounds = clampBoxToViewport(uiState.fabX, uiState.fabY, w, h, FAB_MARGIN);
      const side = (bounds.x + w / 2) < bounds.vw / 2 ? 'left' : 'right';
      const ySpan = bounds.maxY - bounds.minY;
      const yRatio = ySpan > 0 ? clamp((bounds.y - bounds.minY) / ySpan, 0, 1) : 0.78;

      runtime.config.fabSide = side;
      runtime.config.fabYRatio = Number(yRatio.toFixed(4));
      saveConfig(runtime.config);
      applyFabPosition({ animate: true });
    };

    dock.addEventListener('pointerdown', (event) => {
      if (event.button !== 0 && event.pointerType === 'mouse') return;
      pointerId = event.pointerId;
      startX = event.clientX;
      startY = event.clientY;
      origX = uiState.fabX;
      origY = uiState.fabY;
      dragging = false;
      window.addEventListener('pointermove', onMove, true);
      window.addEventListener('pointerup', finishDrag, true);
      window.addEventListener('pointercancel', finishDrag, true);
      window.addEventListener('blur', finishDrag);
    });
  }

  function bindPanelDrag(head, win, shield) {
    if (!head || !win) return;
    let pointerId = null;
    let startX = 0;
    let startY = 0;
    let origX = 0;
    let origY = 0;
    let dragging = false;

    const onMove = (event) => {
      if (pointerId === null || event.pointerId !== pointerId) return;
      const dx = event.clientX - startX;
      const dy = event.clientY - startY;
      if (!dragging) {
        if (Math.hypot(dx, dy) < DRAG_THRESHOLD) return;
        dragging = true;
        win.classList.remove('is-repositioning');
        win.classList.add('is-dragging');
        if (shield) shield.hidden = false;
      }
      event.preventDefault();
      const w = win.offsetWidth || 660;
      const h = win.offsetHeight || 548;
      const next = clampBoxToViewport(origX + dx, origY + dy, w, h, WIN_MARGIN);
      uiState.panelX = next.x;
      uiState.panelY = next.y;
      win.style.transform = 'translate3d(' + next.x + 'px,' + next.y + 'px,0)';
    };

    const finishDrag = (event) => {
      if (pointerId === null) return;
      if (event && event.pointerId != null && event.pointerId !== pointerId) return;
      const activeId = pointerId;
      pointerId = null;

      window.removeEventListener('pointermove', onMove, true);
      window.removeEventListener('pointerup', finishDrag, true);
      window.removeEventListener('pointercancel', finishDrag, true);
      window.removeEventListener('blur', finishDrag);
      try { if (head.hasPointerCapture && head.hasPointerCapture(activeId)) head.releasePointerCapture(activeId); } catch (error) { /* ignore */ }

      if (shield) shield.hidden = true;
      win.classList.remove('is-dragging');

      if (!dragging) return;
      dragging = false;

      const w = win.offsetWidth || 660;
      const h = win.offsetHeight || 548;
      const bounds = clampBoxToViewport(uiState.panelX, uiState.panelY, w, h, WIN_MARGIN);
      const xSpan = bounds.maxX - bounds.minX;
      const ySpan = bounds.maxY - bounds.minY;
      runtime.config.panelXRatio = xSpan > 0 ? Number(clamp((bounds.x - bounds.minX) / xSpan, 0, 1).toFixed(4)) : 0.5;
      runtime.config.panelYRatio = ySpan > 0 ? Number(clamp((bounds.y - bounds.minY) / ySpan, 0, 1).toFixed(4)) : 0.5;
      saveConfig(runtime.config);
    };

    head.addEventListener('pointerdown', (event) => {
      if (event.button !== 0 && event.pointerType === 'mouse') return;
      if (event.target && event.target.closest('button, a, input')) return;
      pointerId = event.pointerId;
      startX = event.clientX;
      startY = event.clientY;
      origX = uiState.panelX;
      origY = uiState.panelY;
      dragging = false;
      try { head.setPointerCapture(pointerId); } catch (error) { /* ignore */ }
      window.addEventListener('pointermove', onMove, true);
      window.addEventListener('pointerup', finishDrag, true);
      window.addEventListener('pointercancel', finishDrag, true);
      window.addEventListener('blur', finishDrag);
    });

    head.addEventListener('dblclick', (event) => {
      if (event.target && event.target.closest('button, a, input')) return;
      runtime.config.panelXRatio = null;
      runtime.config.panelYRatio = null;
      saveConfig(runtime.config);
      applyPanelPosition({ animate: true });
      setStatus('窗口已居中');
    });
  }

  function installViewportGuard() {
    if (uiState.viewportGuardInstalled) return;
    uiState.viewportGuardInstalled = true;
    let lastVp = getViewportSize();

    const scheduleClamp = () => {
      if (uiState.clampRaf) return;
      uiState.clampRaf = requestAnimationFrame(() => {
        uiState.clampRaf = 0;
        lastVp = getViewportSize();
        applyFabPosition({ animate: false });
        applyPanelPosition({ animate: false });
        syncSidebarDock();
        updatePanelMeta();
      });
    };

    window.addEventListener('resize', scheduleClamp, { passive: true });
    document.addEventListener('fullscreenchange', scheduleClamp);
    if (window.visualViewport) window.visualViewport.addEventListener('resize', scheduleClamp, { passive: true });
    if (typeof ResizeObserver === 'function') {
      try {
        const ro = new ResizeObserver(() => {
          const cur = getViewportSize();
          if (cur.w !== lastVp.w || cur.h !== lastVp.h) scheduleClamp();
        });
        ro.observe(document.documentElement);
      } catch (error) { /* ignore */ }
    }
    try {
      const mo = new MutationObserver(scheduleClamp);
      mo.observe(document.body, { attributes: true, attributeFilter: ['class'] });
    } catch (error) { /* ignore */ }
  }

  function resetUiPositions() {
    runtime.config.fabSide = 'right';
    runtime.config.fabYRatio = 0.78;
    runtime.config.panelXRatio = null;
    runtime.config.panelYRatio = null;
    saveConfig(runtime.config);
    applyFabPosition({ animate: true });
    applyPanelPosition({ animate: true });
    setStatus('悬浮球与窗口位置已重置', 'ok');
  }

  function switchTab(tabName, persist) {
    const valid = ['play', 'danmaku', 'mod', 'logs', 'sc'].includes(tabName) ? tabName : 'play';
    panelQueryAll('[data-tab]').forEach((btn) => {
      const active = btn.dataset.tab === valid;
      btn.classList.toggle('is-active', active);
      btn.setAttribute('aria-selected', active ? 'true' : 'false');
    });
    panelQueryAll('[data-panel]').forEach((pane) => {
      pane.hidden = pane.dataset.panel !== valid;
    });
    if (persist !== false && runtime.config.activeTab !== valid) {
      runtime.config.activeTab = valid;
      saveConfig(runtime.config);
    }
    if (valid === 'logs') renderSendLog();
    if (valid === 'sc') renderScLog();
  }

  function isPanelOpen() {
    const win = panelQuery('.blex-win');
    return !!(win && !win.hidden);
  }

  function openPanel() {
    const win = panelQuery('.blex-win');
    const fab = panelQuery('.blex-fab-main');
    if (!win) return;
    cancelAnimationFrame(uiState.openRaf);
    win.style.visibility = 'hidden';
    win.hidden = false;
    applyPanelPosition({ animate: false });
    win.style.visibility = '';
    uiState.openRaf = requestAnimationFrame(() => {
      uiState.openRaf = 0;
      if (!win.hidden) win.classList.add('is-open');
    });
    if (fab) {
      fab.classList.add('is-open');
      fab.setAttribute('aria-expanded', 'true');
    }
    if (runtime.sidebarDockBtn && runtime.sidebarDockBtn.isConnected) {
      runtime.sidebarDockBtn.classList.add('is-open');
      runtime.sidebarDockBtn.setAttribute('aria-expanded', 'true');
    }
    syncPanelFromConfig(false);
    updateDirtyState();
    renderSendLog();
    renderScLog();
    updatePanelMeta();
  }

  function closePanel() {
    hideToastOpacityPreview(true);
    const win = panelQuery('.blex-win');
    const fab = panelQuery('.blex-fab-main');
    cancelAnimationFrame(uiState.openRaf);
    uiState.openRaf = 0;
    if (!win || win.hidden) return;
    win.classList.remove('is-open');
    win.hidden = true;
    if (fab) {
      fab.classList.remove('is-open');
      fab.setAttribute('aria-expanded', 'false');
    }
    if (runtime.sidebarDockBtn && runtime.sidebarDockBtn.isConnected) {
      runtime.sidebarDockBtn.classList.remove('is-open');
      runtime.sidebarDockBtn.setAttribute('aria-expanded', 'false');
    }
  }

  function closePanelIfOpen() {
    if (!isPanelOpen()) return false;
    closePanel();
    return true;
  }

  function togglePanel() {
    if (isPanelOpen()) closePanel();
    else openPanel();
  }

  function switchHtml(field, label, checked, desc) {
    return '<div class="blex-item">' +
      '<div class="blex-item-info">' +
      '<span class="blex-item-title">' + escapeHtml(label) + '</span>' +
      (desc ? '<span class="blex-item-desc">' + escapeHtml(desc) + '</span>' : '') +
      '</div>' +
      '<label class="blex-switch">' +
      '<input type="checkbox" role="switch" data-field="' + escapeHtml(field) + '" data-save="instant"' + (checked ? ' checked' : '') + '>' +
      '<span class="blex-switch-track"></span>' +
      '</label>' +
      '</div>';
  }

  function buildModuleCardHtml(opts) {
    const expanded = !!opts.enabled;
    return '<section class="blex-card' + (expanded ? ' is-expanded' : '') + (opts.enabled ? ' is-enabled' : '') + '" data-card="' + escapeHtml(opts.id) + '">' +
      '<div class="blex-card-head">' +
      '<button type="button" class="blex-card-toggle" data-card-toggle="' + escapeHtml(opts.id) + '" aria-expanded="' + (expanded ? 'true' : 'false') + '">' +
      '<span class="blex-card-chevron">' + UI_ICONS.chevron + '</span>' +
      '<span class="blex-card-meta">' +
      '<span class="blex-card-title-row">' +
      '<span class="blex-card-title">' + escapeHtml(opts.title) + '</span>' +
      (opts.tag ? '<span class="blex-tag">' + escapeHtml(opts.tag) + '</span>' : '') +
      '</span>' +
      '<span class="blex-card-sub" data-role="card-summary-' + escapeHtml(opts.id) + '">' + escapeHtml(opts.summary || '') + '</span>' +
      '</span>' +
      '</button>' +
      '<label class="blex-switch">' +
      '<input type="checkbox" role="switch" data-field="' + escapeHtml(opts.switchField) + '" data-save="instant" data-card-switch="' + escapeHtml(opts.id) + '"' + (opts.enabled ? ' checked' : '') + '>' +
      '<span class="blex-switch-track"></span>' +
      '</label>' +
      '</div>' +
      '<div class="blex-card-body"' + (expanded ? '' : ' hidden') + '>' + opts.bodyHtml + '</div>' +
      '</section>';
  }

  function buildPanelTemplate(c) {
    return [
      '<div class="blex-drag-shield" hidden></div>',
      '<div class="blex-fab-dock" data-side="' + escapeHtml(c.fabSide) + '">',
      '<button type="button" class="blex-fab blex-fab-main" data-action="toggle-panel" aria-label="打开哔哩哔哩直播间助手" aria-expanded="false">',
      '<span class="blex-fab-inner">' + UI_ICONS.brand + '</span>',
      '<span class="blex-fab-tip">直播助手 · 拖动贴边</span>',
      '</button>',
      '</div>',

      '<section class="blex-win" role="dialog" aria-label="哔哩哔哩直播间助手设置" hidden>',

      '<header class="blex-win-head" title="拖动移动窗口，双击居中">',
      '<div class="blex-head-left">',
      '<span class="blex-grip">' + UI_ICONS.grip + '</span>',
      '<span class="blex-brand-mark">' + UI_ICONS.brand + '</span>',
      '<strong class="blex-win-title">哔哩哔哩直播助手</strong>',
      '<span class="blex-ver">v' + escapeHtml(SCRIPT_VERSION) + '</span>',
      '</div>',
      '<div class="blex-head-right">',
      '<span class="blex-room-pill" data-role="room-pill">房间 · 未识别</span>',
      '<button type="button" class="blex-icon-btn" data-action="reset-pos" title="重置悬浮球与窗口位置" aria-label="重置位置">' + UI_ICONS.reset + '</button>',
      '<button type="button" class="blex-icon-btn" data-action="close-panel" title="关闭面板 (Esc)" aria-label="关闭面板">' + UI_ICONS.close + '</button>',
      '</div>',
      '</header>',

      '<div class="blex-win-main">',
      '<aside class="blex-nav">',
      '<div class="blex-nav-list" role="tablist">',
      '<button type="button" class="blex-nav-btn" role="tab" data-tab="play">' + UI_ICONS.play + '<span>播放控制</span><span class="blex-nav-dot" data-nav-dot="play"></span></button>',
      '<button type="button" class="blex-nav-btn" role="tab" data-tab="danmaku">' + UI_ICONS.danmaku + '<span>弹幕增强</span><span class="blex-nav-dot" data-nav-dot="danmaku"></span></button>',
      '<button type="button" class="blex-nav-btn" role="tab" data-tab="mod">' + UI_ICONS.mod + '<span>屏蔽管理</span><span class="blex-nav-dot" data-nav-dot="mod"></span></button>',
      '<button type="button" class="blex-nav-btn" role="tab" data-tab="logs">' + UI_ICONS.logs + '<span>发送记录</span><span class="blex-nav-count" data-role="nav-log-count" hidden>0</span></button>',
      '<button type="button" class="blex-nav-btn" role="tab" data-tab="sc">' + UI_ICONS.sc + '<span>SC 历史</span><span class="blex-nav-count" data-role="nav-sc-count" hidden>0</span></button>',
      '</div>',
      '</aside>',

      '<main class="blex-content">',

      // 1. 播放控制
      '<section class="blex-pane" data-panel="play">',
      '<h3 class="blex-sec-title">播放控制</h3>',
      '<div class="blex-group">',
      switchHtml('autoWebFullscreen', '自动网页全屏', c.autoWebFullscreen, '刚进入直播间时自动网页全屏一次，手动退出后不再重复'),
      switchHtml('autoHighestQuality', '自动最高画质', c.autoHighestQuality, '自动切换至当前可用最高画质线路'),
      '</div>',
      '</section>',

      // 2. 弹幕增强
      '<section class="blex-pane" data-panel="danmaku" hidden>',
      '<h3 class="blex-sec-title">弹幕交互</h3>',
      '<div class="blex-group">',
      switchHtml('playerDanmakuMenuEnabled', '播放器弹幕悬停菜单', c.playerDanmakuMenuEnabled, '悬停飞行弹幕时暂停并显示 复制 / +1（支持 @回复）'),
      switchHtml('plusOneButtonsEnabled', '弹幕列表 +1 按钮', c.plusOneButtonsEnabled, '聊天区每条弹幕后显示 +1（支持表情包与 @回复）'),
      switchHtml('copyButtonsEnabled', '弹幕列表复制按钮', c.copyButtonsEnabled, '聊天区每条弹幕后显示一键复制按钮'),
      '</div>',

      '<h3 class="blex-sec-title">发送与分段</h3>',
      '<div class="blex-group">',
      switchHtml('sendConfirmEnabled', '发送回流校验', c.sendConfirmEnabled, '结合接口屏蔽标记、页面回流与服务端记录校验是否发出'),
      switchHtml('longDanmakuSplitEnabled', '超长弹幕自动分段发送', c.longDanmakuSplitEnabled, '自动将输入框回车替换为空格，解除字数限制并多色分段逐条确认发出'),
      '<div class="blex-item" data-field-wrap="splitSendIntervalSeconds">',
      '<div class="blex-item-info"><span class="blex-item-title">分段发送最小间隔</span><span class="blex-item-desc">超长弹幕分批串行发送时每段之间的最小间隔（默认 1.5 秒）</span></div>',
      '<div class="blex-inline-num">',
      '<span class="blex-dirty-tag">未保存</span>',
      '<input type="number" class="blex-input blex-input-sm" min="0.8" max="10" step="0.1" data-field="splitSendIntervalSeconds" data-save="manual" value="' + escapeHtml(c.splitSendIntervalSeconds) + '">',
      '<span class="blex-unit">秒</span>',
      '</div>',
      '</div>',
      '</div>',

      '<h3 class="blex-sec-title">提示与浮层</h3>',
      '<div class="blex-group">',
      switchHtml('blockOfficialChatToast', '屏蔽官方输入框提示', c.blockOfficialChatToast, '屏蔽 B 站原生频率过快/超字数等输入框 .lr-toast 提示'),
      '<div class="blex-item" data-field-wrap="sendFailToastSeconds">',
      '<div class="blex-item-info"><span class="blex-item-title">失败提示停留时长</span><span class="blex-item-desc">普通弹幕失败 Toast 自动消失秒数（默认 20 秒，悬停暂停计时）</span></div>',
      '<div class="blex-inline-num">',
      '<span class="blex-dirty-tag">未保存</span>',
      '<input type="number" class="blex-input blex-input-sm" min="1" max="300" data-field="sendFailToastSeconds" data-save="manual" value="' + escapeHtml(c.sendFailToastSeconds) + '">',
      '<span class="blex-unit">秒</span>',
      '</div>',
      '</div>',
      '<div class="blex-item" data-field-wrap="emoteFailToastSeconds">',
      '<div class="blex-item-info"><span class="blex-item-title">表情失败提示时长</span><span class="blex-item-desc">未拥有表情包等表情发送失败提示的停留秒数（默认 5 秒，仅作提示）</span></div>',
      '<div class="blex-inline-num">',
      '<span class="blex-dirty-tag">未保存</span>',
      '<input type="number" class="blex-input blex-input-sm" min="1" max="300" data-field="emoteFailToastSeconds" data-save="manual" value="' + escapeHtml(c.emoteFailToastSeconds) + '">',
      '<span class="blex-unit">秒</span>',
      '</div>',
      '</div>',
      '<div class="blex-item blex-item-slider">',
      '<div class="blex-item-info"><span class="blex-item-title">提示浮层背景透明度</span><span class="blex-item-desc">输入框上方 Toast、进度条与确认框的半透明背景透明度（默认 50%）</span></div>',
      '<div class="blex-slider-wrap">',
      '<input type="range" class="blex-range" min="10" max="100" step="5" data-field="toastOpacity" data-save="instant" value="' + escapeHtml(c.toastOpacity) + '" style="--pct:' + Math.round(((clamp(Number(c.toastOpacity) || DEFAULT_TOAST_OPACITY, 10, 100) - 10) / 90) * 100) + '%">',
      '<span class="blex-slider-val" data-value-for="toastOpacity">' + escapeHtml(c.toastOpacity) + '%</span>',
      '</div>',
      '</div>',
      '</div>',
      '</section>',

      // 3. 屏蔽管理
      '<section class="blex-pane" data-panel="mod" hidden>',
      '<h3 class="blex-sec-title">弹幕过滤</h3>',
      buildModuleCardHtml({
        id: 'hide',
        title: '本地关键词屏蔽',
        switchField: 'hideKeywordEnabled',
        enabled: c.hideKeywordEnabled,
        bodyHtml: [
          '<div class="blex-field" data-field-wrap="hideKeywordText">',
          '<label class="blex-label"><span>屏蔽词（每行一个，仅本地隐藏）</span><span class="blex-label-right"><span class="blex-count" data-count-for="hideKeywordText"></span><span class="blex-dirty-tag">未保存</span></span></label>',
          '<textarea class="blex-textarea" rows="5" placeholder="输入需要本地隐藏的关键词，每行一个" data-field="hideKeywordText" data-save="manual">' + escapeHtml(c.hideKeywordText) + '</textarea>',
          '</div>'
        ].join('')
      }),
      '</section>',

      // 4. 发送记录
      '<section class="blex-pane blex-pane-logs" data-panel="logs" hidden>',
      '<div class="blex-meta-strip">',
      '<div class="blex-meta-cell"><span class="blex-meta-k">当前房间</span><strong class="blex-meta-v" data-role="meta-room">--</strong></div>',
      '<div class="blex-meta-cell"><span class="blex-meta-k">回流校验</span><strong class="blex-meta-v" data-role="meta-verify">已开启</strong></div>',
      '<div class="blex-meta-cell"><span class="blex-meta-k">待发队列</span><strong class="blex-meta-v" data-role="meta-queue">0 条</strong></div>',
      '</div>',
      '<div class="blex-log-cache-bar">',
      '<span class="blex-log-cache-info" data-role="log-cache-info">按房间缓存 · 已存 0 / ' + escapeHtml(c.sendLogMaxItems) + ' 条</span>',
      '<label class="blex-log-limit-ctrl" title="超过上限后自动丢弃最早保存的记录（10–1000 条）">',
      '<span>保存上限</span>',
      '<input type="number" class="blex-input blex-input-xs" min="' + MIN_SEND_LOG_LIMIT + '" max="' + MAX_SEND_LOG_LIMIT + '" step="10" data-field="sendLogMaxItems" data-save="instant" value="' + escapeHtml(c.sendLogMaxItems) + '">',
      '<span>条</span>',
      '</label>',
      '</div>',
      '<div class="blex-log-toolbar">',
      '<div class="blex-filter-group">',
      '<button type="button" class="blex-chip is-active" data-log-filter="all">全部 <em data-role="filter-count">0</em></button>',
      '<button type="button" class="blex-chip" data-log-filter="ok">已确认 <em data-role="filter-count">0</em></button>',
      '<button type="button" class="blex-chip" data-log-filter="pending">待确认 <em data-role="filter-count">0</em></button>',
      '<button type="button" class="blex-chip" data-log-filter="fail">失败 <em data-role="filter-count">0</em></button>',
      '</div>',
      '<div class="blex-log-ops">',
      '<button type="button" class="blex-btn blex-btn-ghost" data-action="refresh-log">刷新</button>',
      '<button type="button" class="blex-btn blex-btn-ghost" data-action="clear-queue">清队列</button>',
      '<button type="button" class="blex-btn blex-btn-ghost" data-action="clear-log">清记录</button>',
      '</div>',
      '</div>',
      '<div class="blex-log" id="blex-send-log"></div>',
      '</section>',

      // 6. SC 历史
      '<section class="blex-pane blex-pane-sc" data-panel="sc" hidden>',
      '<div class="blex-meta-strip">',
      '<div class="blex-meta-cell"><span class="blex-meta-k">当前房间</span><strong class="blex-meta-v" data-role="sc-meta-room">--</strong></div>',
      '<div class="blex-meta-cell"><span class="blex-meta-k">已存 SC</span><strong class="blex-meta-v" data-role="sc-meta-count">0 条</strong></div>',
      '<div class="blex-meta-cell"><span class="blex-meta-k">累计金额</span><strong class="blex-meta-v is-sc-sum" data-role="sc-meta-sum">¥0</strong></div>',
      '</div>',
      '<div class="blex-log-cache-bar">',
      '<span class="blex-log-cache-info" data-role="sc-cache-info">按房间缓存 · 已存 0 / ' + escapeHtml(c.scLogMaxItems) + ' 条</span>',
      '<label class="blex-log-limit-ctrl" title="超过上限后自动丢弃最早保存的 SC 记录（50–5000 条）">',
      '<span>保存上限</span>',
      '<input type="number" class="blex-input blex-input-xs" min="' + MIN_SC_LOG_LIMIT + '" max="' + MAX_SC_LOG_LIMIT + '" step="50" data-field="scLogMaxItems" data-save="instant" value="' + escapeHtml(c.scLogMaxItems) + '">',
      '<span>条</span>',
      '</label>',
      '</div>',
      '<div class="blex-sc-panel-toolbar">',
      '<input type="text" class="blex-input blex-sc-panel-search" data-role="sc-panel-search" placeholder="搜索发送人、UID 或留言内容..." autocomplete="off" spellcheck="false">',
      '<div class="blex-log-ops">',
      '<button type="button" class="blex-btn blex-btn-ghost" data-action="sync-sc-log">同步</button>',
      '<button type="button" class="blex-btn blex-btn-ghost" data-action="export-sc-log">复制全部</button>',
      '<button type="button" class="blex-btn blex-btn-ghost" data-action="clear-sc-log">清空</button>',
      '</div>',
      '</div>',
      '<div class="blex-sc-panel-list" id="blex-sc-log"></div>',
      '</section>',

      '</main>',
      '</div>',

      '<footer class="blex-win-foot">',
      '<div class="blex-status" data-role="status"></div>',
      '<div class="blex-foot-actions">',
      '<span class="blex-dirty-hint" data-role="dirty-hint">开关即时生效</span>',
      '<button type="button" class="blex-btn blex-btn-ghost" data-action="revert-rules" hidden>还原</button>',
      '<button type="button" class="blex-btn blex-btn-primary" data-action="save" disabled>保存规则</button>',
      '</div>',
      '</footer>',

      '</section>'
    ].join('');
  }

  function bindPanelEvents(shadow) {
    shadow.addEventListener('click', (event) => {
      const target = event.target;
      if (!target || !target.closest) return;

      const tab = target.closest('[data-tab]');
      if (tab) { switchTab(tab.dataset.tab, true); return; }

      const cardToggle = target.closest('[data-card-toggle]');
      if (cardToggle) {
        setCardExpanded(cardToggle.dataset.cardToggle, 'toggle');
        return;
      }

      const filterBtn = target.closest('[data-log-filter]');
      if (filterBtn) {
        runtime.logFilter = filterBtn.dataset.logFilter || 'all';
        renderSendLog();
        return;
      }

      const scPanelBtn = target.closest('[data-sc-panel-act]');
      if (scPanelBtn) {
        const act = scPanelBtn.dataset.scPanelAct;
        const idx = Number(scPanelBtn.dataset.scPanelIdx);
        const filtered = filterScEntries(runtime.scLog, runtime.scSearchQuery);
        const item = filtered[idx];
        if (item) {
          if (act === 'copy') {
            copyText(item.message).then((ok) => setStatus(ok ? '已复制 SC 内容' : '复制失败', ok ? 'ok' : 'err'));
          } else if (act === 'at') {
            atScSender(item.uid, item.uname, item.isMystery);
          }
        }
        return;
      }

      const btn = target.closest('[data-action]');
      if (!btn) return;
      switch (btn.dataset.action) {
        case 'toggle-panel':
          if (Date.now() < uiState.suppressFabClickUntil) return;
          togglePanel();
          break;
        case 'close-panel': closePanel(); break;
        case 'reset-pos': resetUiPositions(); break;
        case 'save': saveManualRules(); break;
        case 'revert-rules': revertManualRules(); break;
        case 'clear-queue':
          runtime.sendQueue.length = 0;
          runtime.pendingConfirms.length = 0;
          updatePanelMeta();
          setStatus('发送队列已清空', 'ok');
          break;
        case 'refresh-log':
          syncSendLogRoom(resolveSendLogRoomId(), { forceReload: true });
          renderSendLog();
          setStatus('发送记录已刷新');
          break;
        case 'clear-log': clearSendLog(); break;
        case 'sync-sc-log':
          syncScLogRoom(resolveSendLogRoomId(), { forceReload: true });
          fetchActiveSuperChats(true).then((res) => {
            renderScLog();
            setStatus(res.ok ? ('SC 同步完成：拉取 ' + res.fetched + ' 条，新增 ' + res.added + ' 条') : 'SC 同步失败', res.ok ? 'ok' : 'warn');
          });
          break;
        case 'export-sc-log': {
          const list = filterScEntries(runtime.scLog, runtime.scSearchQuery);
          if (!list.length) {
            setStatus('没有可复制的 Super Chat 记录', 'warn');
            break;
          }
          const dump = list.map((item) =>
            '[' + formatFullTime(item.ts) + '] ' + item.uname +
            (item.uid ? ' (UID ' + item.uid + ')' : '') +
            ' [¥' + item.price + '] ' + item.message +
            (item.messageTrans ? ' （译：' + item.messageTrans + '）' : '')
          ).join('\n');
          copyText(dump).then((ok) => {
            setStatus(ok ? ('已复制 ' + list.length + ' 条 SC 记录') : '复制失败', ok ? 'ok' : 'err');
          });
          break;
        }
        case 'clear-sc-log': {
          if (!runtime.scLog.length) {
            setStatus('当前房间暂无 Super Chat 记录');
            break;
          }
          if (Date.now() < runtime.scPanelClearArmedUntil) {
            clearTimeout(runtime.scPanelClearArmTimer);
            runtime.scPanelClearArmTimer = 0;
            runtime.scPanelClearArmedUntil = 0;
            btn.textContent = '清空';
            btn.classList.remove('is-armed');
            clearScLog();
            break;
          }
          runtime.scPanelClearArmedUntil = Date.now() + 3500;
          btn.textContent = '确认清空';
          btn.classList.add('is-armed');
          clearTimeout(runtime.scPanelClearArmTimer);
          runtime.scPanelClearArmTimer = setTimeout(() => {
            runtime.scPanelClearArmedUntil = 0;
            if (btn.isConnected) { btn.textContent = '清空'; btn.classList.remove('is-armed'); }
          }, 3500);
          break;
        }
      }
    });

    const bindToastOpacityPreview = () => {
      const opacitySlider = panelQuery('input[data-field="toastOpacity"]');
      if (!opacitySlider || opacitySlider.dataset.blexPreviewBound === '1') return;
      opacitySlider.dataset.blexPreviewBound = '1';
      const startPreview = () => {
        showToastOpacityPreview();
        if (typeof runtime.toastPreviewRelease === 'function') return;
        const onRelease = () => {
          hideToastOpacityPreview(false);
        };
        const topWin = safeTopDoc().defaultView || window;
        topWin.addEventListener('pointerup', onRelease, true);
        topWin.addEventListener('pointercancel', onRelease, true);
        topWin.addEventListener('mouseup', onRelease, true);
        topWin.addEventListener('blur', onRelease, true);
        runtime.toastPreviewRelease = () => {
          topWin.removeEventListener('pointerup', onRelease, true);
          topWin.removeEventListener('pointercancel', onRelease, true);
          topWin.removeEventListener('mouseup', onRelease, true);
          topWin.removeEventListener('blur', onRelease, true);
          runtime.toastPreviewRelease = null;
        };
      };
      opacitySlider.addEventListener('pointerdown', startPreview);
      opacitySlider.addEventListener('mousedown', startPreview);
      opacitySlider.addEventListener('keydown', (ev) => {
        if (ev.key === 'ArrowLeft' || ev.key === 'ArrowRight' || ev.key === 'ArrowUp' || ev.key === 'ArrowDown' || ev.key === 'Home' || ev.key === 'End') {
          showToastOpacityPreview();
          clearTimeout(runtime.toastPreviewHideTimer);
          runtime.toastPreviewHideTimer = setTimeout(() => { hideToastOpacityPreview(false); }, 1400);
        }
      });
      opacitySlider.addEventListener('blur', () => { hideToastOpacityPreview(false); });
    };
    bindToastOpacityPreview();

    shadow.addEventListener('input', (event) => {
      const el = event.target;
      if (!el || !el.dataset) return;
      if (el.dataset.role === 'sc-panel-search') {
        runtime.scSearchQuery = el.value;
        renderScLog();
        return;
      }
      if (!el.dataset.field) return;
      const key = el.dataset.field;
      const saveMode = el.dataset.save;

      if (saveMode === 'instant') {
        if (el.type === 'range') {
          const val = Number(el.value);
          updateSliderVisual(el, val);
          runtime.config[key] = val;
          if (key === 'toastOpacity') {
            applyToastOpacity();
            updateToastOpacityPreviewText();
          }
          clearTimeout(uiState.sliderSaveTimer);
          uiState.sliderSaveTimer = setTimeout(() => { saveConfig(runtime.config); }, 180);
        }
        return;
      }

      if (saveMode === 'manual') {
        updateFieldCounters();
        updateDirtyState();
      }
    });

    shadow.addEventListener('change', (event) => {
      const el = event.target;
      if (!el || !el.dataset || !el.dataset.field) return;
      const key = el.dataset.field;
      const saveMode = el.dataset.save;

      if (saveMode === 'instant') {
        if (el.type === 'checkbox') {
          applyImmediateField(key, el.checked, true);
          if (el.dataset.cardSwitch && el.checked) setCardExpanded(el.dataset.cardSwitch, true);
        } else if (el.type === 'range') {
          clearTimeout(uiState.sliderSaveTimer);
          applyImmediateField(key, Number(el.value), true);
        } else if (el.type === 'number') {
          applyImmediateField(key, el.value === '' ? defaultConfig[key] : Number(el.value), true);
        }
        return;
      }

      if (saveMode === 'manual') {
        updateFieldCounters();
        updateDirtyState();
      }
    });

    shadow.addEventListener('keydown', (event) => {
      if (event.key === 'Enter' && event.target && event.target.type === 'number' && event.target.dataset && event.target.dataset.save === 'instant') {
        event.preventDefault();
        event.target.blur();
        return;
      }
      if ((event.ctrlKey || event.metaKey) && event.key.toLowerCase() === 's') {
        event.preventDefault();
        if (getDirtyManualFields().length) saveManualRules();
        else setStatus('规则已是最新');
      }
    });
  }

  function setCardExpanded(cardId, mode) {
    const card = panelQuery('[data-card="' + cardId + '"]');
    if (!card) return;
    const body = card.querySelector('.blex-card-body');
    const toggle = card.querySelector('[data-card-toggle]');
    if (!body) return;
    const nextOpen = mode === 'toggle' ? body.hidden : !!mode;
    body.hidden = !nextOpen;
    card.classList.toggle('is-expanded', nextOpen);
    if (toggle) toggle.setAttribute('aria-expanded', nextOpen ? 'true' : 'false');
  }

  function updateFieldCounters() {
    const countMap = {
      hideKeywordText: { suffix: '个词', fn: (v) => parseLines(v).length }
    };
    Object.keys(countMap).forEach((key) => {
      const input = panelQuery('[data-field="' + key + '"]');
      const out = panelQuery('[data-count-for="' + key + '"]');
      if (!input || !out) return;
      const meta = countMap[key];
      out.textContent = meta.fn(input.value) + ' ' + meta.suffix;
    });
  }

  function applyImmediateField(key, rawValue, announce) {
    if (!(key in runtime.config)) return;
    const patch = {};
    patch[key] = rawValue;
    runtime.config = normalizeConfig({ ...runtime.config, ...patch });
    saveConfig(runtime.config);

    switch (key) {
      case 'autoWebFullscreen':
        if (!runtime.config.autoWebFullscreen) clearWebModeTimer();
        break;
      case 'autoHighestQuality': scheduleQuality(); break;
      case 'playerDanmakuMenuEnabled':
        if (runtime.config.playerDanmakuMenuEnabled) installPlayerDanmakuMenu();
        else clearHover();
        break;
      case 'plusOneButtonsEnabled':
      case 'copyButtonsEnabled': refreshActionButtons(); break;
      case 'longDanmakuSplitEnabled':
      case 'blockOfficialChatToast':
        refreshAllInputEnhancers();
        break;
      case 'toastOpacity':
        applyToastOpacity();
        break;
      case 'hideKeywordEnabled': applyHideKeywords(); break;
      case 'sendLogMaxItems':
        trimSendLogInPlace();
        saveSendLogForCurrentRoom();
        renderSendLog();
        break;
      case 'scLogMaxItems':
        trimScLogInPlace();
        saveScLogForCurrentRoom();
        updateScDockBadges();
        refreshScPopoverIfOpen();
        renderScLog();
        break;
    }

    syncPanelFromConfig(false);
    updatePanelMeta();

    if (announce) {
      if (key === 'toastOpacity') setStatus('提示浮层背景透明度：' + runtime.config.toastOpacity + '%', 'ok');
      else if (key === 'sendLogMaxItems') setStatus('单房间记录上限：' + runtime.config.sendLogMaxItems + ' 条', 'ok');
      else if (key === 'scLogMaxItems') setStatus('单房间 SC 保存上限：' + runtime.config.scLogMaxItems + ' 条', 'ok');
      else if (INSTANT_FIELD_LABELS[key]) {
        setStatus(INSTANT_FIELD_LABELS[key] + (runtime.config[key] ? '已开启' : '已关闭'), 'ok');
      }
    }
  }

  function getDirtyManualFields() {
    const dirty = [];
    panelQueryAll('[data-save="manual"][data-field]').forEach((el) => {
      const key = el.dataset.field;
      if (!(key in runtime.config)) return;
      let isDiff = false;
      if (el.type === 'number') {
        isDiff = el.value === '' || Number(el.value) !== Number(runtime.config[key]);
      } else {
        isDiff = el.value !== String(runtime.config[key] == null ? '' : runtime.config[key]);
      }
      if (isDiff) dirty.push({ key: key, el: el });
    });
    return dirty;
  }

  function updateDirtyState() {
    const dirty = getDirtyManualFields();
    const dirtyKeys = new Set(dirty.map((d) => d.key));
    const dirtyTabs = new Set();

    panelQueryAll('[data-field-wrap]').forEach((wrap) => {
      const hit = dirtyKeys.has(wrap.dataset.fieldWrap);
      wrap.classList.toggle('is-dirty', hit);
      if (hit) {
        const pane = wrap.closest('[data-panel]');
        if (pane && pane.dataset.panel) dirtyTabs.add(pane.dataset.panel);
      }
    });

    ['play', 'danmaku', 'mod'].forEach((tab) => {
      const dot = panelQuery('[data-nav-dot="' + tab + '"]');
      if (dot) dot.classList.toggle('is-dirty', dirtyTabs.has(tab));
    });

    const hint = panelQuery('[data-role="dirty-hint"]');
    const saveBtn = panelQuery('[data-action="save"]');
    const revertBtn = panelQuery('[data-action="revert-rules"]');
    if (dirty.length > 0) {
      if (hint) { hint.textContent = '有 ' + dirty.length + ' 项规则未保存'; hint.classList.add('is-dirty'); }
      if (saveBtn) { saveBtn.disabled = false; saveBtn.textContent = '保存规则'; }
      if (revertBtn) revertBtn.hidden = false;
    } else {
      if (hint) { hint.textContent = '开关即时生效'; hint.classList.remove('is-dirty'); }
      if (saveBtn) { saveBtn.disabled = true; saveBtn.textContent = '规则已同步'; }
      if (revertBtn) revertBtn.hidden = true;
    }
  }

  function saveManualRules() {
    if (!runtime.panelShadow) return;
    const next = { ...runtime.config };
    panelQueryAll('[data-save="manual"][data-field]').forEach((el) => {
      const key = el.dataset.field;
      if (!(key in next)) return;
      if (el.type === 'number') next[key] = el.value === '' ? defaultConfig[key] : Number(el.value);
      else next[key] = el.value;
    });
    runtime.config = normalizeConfig(next);
    saveConfig(runtime.config);
    applyHideKeywords();
    syncPanelFromConfig(true);
    updateDirtyState();
    updatePanelMeta();
    setStatus('规则已保存并生效', 'ok');
  }

  function revertManualRules() {
    syncPanelFromConfig(true);
    updateDirtyState();
    setStatus('已还原未保存的规则');
  }

  function updateSliderVisual(el, val) {
    if (!el) return;
    const min = Number(el.min) || 0;
    const max = Number(el.max) || 100;
    const pct = max > min ? clamp(((val - min) / (max - min)) * 100, 0, 100) : 0;
    el.style.setProperty('--pct', pct.toFixed(1) + '%');
    const readout = panelQuery('[data-value-for="' + el.dataset.field + '"]');
    if (readout) readout.textContent = Math.round(val) + '%';
  }

  function syncPanelFromConfig(includeManual) {
    if (!runtime.panelShadow) return;
    const c = runtime.config;
    panelQueryAll('[data-field]').forEach((el) => {
      const key = el.dataset.field;
      if (!(key in c)) return;
      const isManual = el.dataset.save === 'manual';
      if (isManual && !includeManual) return;
      if (el.tagName === 'TEXTAREA' && runtime.panelShadow && runtime.panelShadow.activeElement === el) return;
      if (el.type === 'checkbox') {
        el.checked = !!c[key];
      } else if (el.type === 'range') {
        el.value = String(c[key]);
        updateSliderVisual(el, Number(c[key]));
      } else {
        el.value = String(c[key] == null ? '' : c[key]);
      }
    });
    updateFieldCounters();
  }

  function updatePanelMeta() {
    if (!runtime.panelShadow) return;
    const c = runtime.config;
    const roomText = runtime.roomId ? String(runtime.roomId) : '未识别';

    const roomPill = panelQuery('[data-role="room-pill"]');
    if (roomPill) roomPill.textContent = '房间 · ' + roomText;

    const metaRoom = panelQuery('[data-role="meta-room"]');
    const metaVerify = panelQuery('[data-role="meta-verify"]');
    const metaQueue = panelQuery('[data-role="meta-queue"]');
    if (metaRoom) metaRoom.textContent = roomText;
    if (metaVerify) {
      metaVerify.textContent = c.sendConfirmEnabled ? '已开启' : '已关闭';
      metaVerify.classList.toggle('is-ok', !!c.sendConfirmEnabled);
    }
    if (metaQueue) metaQueue.textContent = runtime.sendQueue.length + ' 条';

    const navCount = panelQuery('[data-role="nav-log-count"]');
    if (navCount) {
      const q = runtime.sendQueue.length;
      const total = runtime.sendLog.length;
      navCount.hidden = q === 0 && total === 0;
      navCount.textContent = String(q > 0 ? q : total);
      navCount.classList.toggle('is-queue', q > 0);
    }
    const navScCount = panelQuery('[data-role="nav-sc-count"]');
    if (navScCount) {
      const scTotal = runtime.scLog.length;
      navScCount.hidden = scTotal === 0;
      navScCount.textContent = String(scTotal);
    }

    const modDot = panelQuery('[data-nav-dot="mod"]');
    if (modDot) modDot.classList.toggle('is-on', !!c.hideKeywordEnabled);

    const hideCard = panelQuery('[data-card="hide"]');
    if (hideCard) hideCard.classList.toggle('is-enabled', !!c.hideKeywordEnabled);
    const hideSum = panelQuery('[data-role="card-summary-hide"]');
    if (hideSum) {
      hideSum.textContent = (c.hideKeywordEnabled ? '已开启 · ' : '未开启 · ') + parseLines(c.hideKeywordText).length + ' 个本地屏蔽词';
    }
  }

  function applyFeatureState() {
    if (runtime.config.playerDanmakuMenuEnabled) installPlayerDanmakuMenu();
    if (!runtime.config.autoWebFullscreen) clearWebModeTimer();
    if (runtime.config.autoHighestQuality) scheduleQuality();
    applyHideKeywords();
    refreshActionButtons();
    refreshAllInputEnhancers();
    applyToastOpacity();
  }

  function setStatus(text, tone) {
    clearTimeout(runtime.statusTimer);
    const el = panelQuery('[data-role="status"]');
    if (el) {
      el.textContent = text || '';
      el.dataset.tone = tone || 'info';
      if (text) {
        runtime.statusTimer = setTimeout(() => {
          if (el.textContent === text) { el.textContent = ''; el.dataset.tone = ''; }
        }, 4500);
      }
    }
    log('status', text);
  }

  function safeTopDoc() {
    try {
      if (window.top && window.top.document && window.top.document.body) return window.top.document;
    } catch (error) { /* 跨域 */ }
    return document;
  }

  function resolveToastMountTarget() {
    const topDoc = safeTopDoc();
    try {
      const fe = topDoc && topDoc.fullscreenElement;
      if (fe) {
        if (fe.tagName === 'IFRAME') {
          const idoc = fe.contentDocument;
          if (idoc && idoc.fullscreenElement) return { container: idoc.fullscreenElement, doc: idoc };
          if (idoc && (idoc.documentElement || idoc.body)) return { container: idoc.documentElement || idoc.body, doc: idoc };
        }
        return { container: fe, doc: topDoc };
      }
    } catch (error) { /* ignore */ }
    // 优先挂载到 <html>（而非 <body>）：B 站活动壳直播间（如 /7777）网页全屏时会隐藏 body 直接子节点
    const topMount = topDoc && (topDoc.documentElement || topDoc.body);
    if (topMount) return { container: topMount, doc: topDoc };
    const localMount = document.documentElement || document.body;
    return localMount ? { container: localMount, doc: document } : null;
  }

  function applyToastOpacityToStack(stack) {
    if (!stack) return;
    const pct = clamp(Math.round(Number(runtime.config.toastOpacity) || DEFAULT_TOAST_OPACITY), 10, 100);
    const alpha = (pct / 100).toFixed(2);
    const activeAlpha = Math.max(0.88, pct / 100).toFixed(2);
    stack.style.setProperty('--blex-toast-alpha', alpha);
    stack.style.setProperty('--blex-toast-alpha-active', activeAlpha);
  }

  function applyToastOpacity() {
    const docs = accessibleDocs();
    for (let i = 0; i < docs.length; i += 1) {
      try {
        const host = docs[i].querySelector('#blex-toast-host');
        const stack = host && host.shadowRoot && host.shadowRoot.querySelector('.blex-toast-stack');
        if (stack) applyToastOpacityToStack(stack);
      } catch (error) { /* ignore */ }
    }
  }

  function updateToastOpacityPreviewText() {
    const el = runtime.toastPreviewEl;
    if (!el || !el.isConnected) return;
    const pct = clamp(Math.round(Number(runtime.config.toastOpacity) || DEFAULT_TOAST_OPACITY), 10, 100);
    const titleEl = el.querySelector('.blex-toast-title');
    if (titleEl) titleEl.textContent = '示例提示 · 背景透明度 ' + pct + '%';
  }

  function hideToastOpacityPreview(immediate) {
    clearTimeout(runtime.toastPreviewHideTimer);
    runtime.toastPreviewHideTimer = 0;
    if (typeof runtime.toastPreviewRelease === 'function') {
      try { runtime.toastPreviewRelease(); } catch (error) { /* ignore */ }
      runtime.toastPreviewRelease = null;
    }
    const el = runtime.toastPreviewEl;
    runtime.toastPreviewEl = null;
    if (!el) return;
    el.classList.remove('is-show');
    const finish = () => {
      try { el.remove(); } catch (error) { /* ignore */ }
      const stack = getToastStack();
      if (!stack || !stack.children.length) stopToastPositionWatchers();
    };
    if (immediate) finish();
    else setTimeout(finish, 160);
  }

  function showToastOpacityPreview() {
    clearTimeout(runtime.toastPreviewHideTimer);
    runtime.toastPreviewHideTimer = 0;
    // 若当前已有真实失败提示显示，直接实时调整其透明度即可，不重复叠放
    if (runtime.failToastState.cardEl && runtime.failToastState.cardEl.isConnected) {
      applyToastOpacity();
      return;
    }
    const stack = getToastStack();
    if (!stack) return;
    const host = stack.getRootNode && stack.getRootNode().host;
    if (host && host.parentNode && host !== host.parentNode.lastElementChild) {
      try { host.parentNode.appendChild(host); } catch (error) { /* ignore */ }
    }
    let card = runtime.toastPreviewEl;
    if (!card || !card.isConnected || card.parentNode !== stack) {
      if (card) { try { card.remove(); } catch (error) { /* ignore */ } }
      const doc = stack.ownerDocument || document;
      card = doc.createElement('div');
      card.className = 'blex-toast is-preview';
      card.setAttribute('aria-hidden', 'true');
      const pct = clamp(Math.round(Number(runtime.config.toastOpacity) || DEFAULT_TOAST_OPACITY), 10, 100);
      card.innerHTML =
        '<div class="blex-toast-progress" aria-hidden="true"><div class="blex-toast-progress-bar" style="transform:scaleX(0.68)"></div></div>' +
        '<div class="blex-toast-top">' +
          '<span class="blex-toast-ico">' + UI_ICONS.alert + '</span>' +
          '<span class="blex-toast-title">示例提示 · 背景透明度 ' + pct + '%</span>' +
          '<span class="blex-toast-cd">12s</span>' +
          '<span class="blex-toast-x">' + UI_ICONS.close + '</span>' +
        '</div>' +
        '<div class="blex-toast-msg">「这是一条弹幕失败提示的透明度预览」</div>' +
        '<div class="blex-toast-actions">' +
          '<span class="blex-toast-btn blex-toast-btn-refill">' + UI_ICONS.refill + '<span>填回输入框</span></span>' +
        '</div>';
      stack.appendChild(card);
      runtime.toastPreviewEl = card;
    }
    applyToastOpacityToStack(stack);
    updateToastOpacityPreviewText();
    positionToastStack(stack);
    ensureToastPositionWatchers(stack);
    requestAnimationFrame(() => {
      if (runtime.toastPreviewEl !== card || !card.isConnected) return;
      positionToastStack(stack);
      card.classList.add('is-show');
    });
  }

  function getToastStack() {
    const target = resolveToastMountTarget();
    if (!target || !target.container || !target.doc) return null;
    const { container, doc } = target;

    // 清理其它文档中的旧 host（例如进入/退出 iframe 全屏时）
    const docs = accessibleDocs();
    for (let i = 0; i < docs.length; i += 1) {
      if (docs[i] === doc) continue;
      try {
        const stale = docs[i].querySelector('#blex-toast-host');
        if (stale) stale.remove();
      } catch (error) { /* ignore */ }
    }

    let host = doc.querySelector('#blex-toast-host');
    if (!host) {
      host = doc.createElement('div');
      host.id = 'blex-toast-host';
      host.style.cssText = 'position:fixed;inset:0;width:0;height:0;z-index:2147483647;pointer-events:none;visibility:visible!important;';
      const sr = host.attachShadow({ mode: 'open' });
      sr.innerHTML = '<style>:host{all:initial;font-family:-apple-system,BlinkMacSystemFont,"PingFang SC","Hiragino Sans GB","Microsoft YaHei","Segoe UI",sans-serif;color:#18191c}*,*::before,*::after{box-sizing:border-box}button,textarea,input{font:inherit;color:inherit}[hidden]{display:none!important}' + buildToastCss() + '</style><div class="blex-toast-stack" aria-live="polite"></div>';
      container.appendChild(host);
    } else if (host.parentNode !== container) {
      container.appendChild(host);
    }
    const stack = host.shadowRoot ? host.shadowRoot.querySelector('.blex-toast-stack') : null;
    if (stack) applyToastOpacityToStack(stack);
    return stack;
  }

  function positionToastStack(stack) {
    if (!stack || !stack.isConnected) return;
    applyToastOpacityToStack(stack);
    const doc = stack.ownerDocument || safeTopDoc();
    const view = doc.defaultView || window;
    const vw = doc.documentElement.clientWidth || view.innerWidth || 1280;
    const vh = doc.documentElement.clientHeight || view.innerHeight || 720;

    let anchor = captureDanmakuAnchor(doc);
    if (!anchor && runtime.toastAnchorCache) {
      const cache = runtime.toastAnchorCache;
      const fresh = Date.now() - cache.at < 120000;
      const sameViewport = cache.doc === doc &&
        Math.abs(cache.vw - vw) <= 48 &&
        Math.abs(cache.vh - vh) <= 48 &&
        cache.fullMode === isFullscreenLike();
      if (fresh && sameViewport) anchor = cache;
    }

    const edgePad = 12;
    const maxW = Math.min(340, Math.max(220, vw - edgePad * 2));
    stack.style.maxWidth = maxW + 'px';
    stack.style.alignItems = 'center';

    if (anchor) {
      const gap = 10;
      stack.style.top = 'auto';
      stack.style.right = 'auto';
      stack.style.transform = 'none';
      const measuredW = Math.min(maxW, stack.offsetWidth || Math.min(288, maxW));
      const centerX = (anchor.left + anchor.right) / 2;
      const leftPx = Math.round(clamp(centerX - measuredW / 2, edgePad, Math.max(edgePad, vw - measuredW - edgePad)));
      const bottomPx = Math.round(clamp(vh - anchor.top + gap, edgePad, Math.max(edgePad, vh - 80)));
      stack.style.left = leftPx + 'px';
      stack.style.bottom = bottomPx + 'px';
      stack.dataset.anchor = 'above-center';
      return;
    }

    // 未检测到输入框时兜底到底部居中
    stack.style.left = '50%';
    stack.style.right = 'auto';
    stack.style.top = 'auto';
    stack.style.bottom = '72px';
    stack.style.transform = 'translateX(-50%)';
    stack.dataset.anchor = 'fallback';
  }

  function stopToastPositionWatchers() {
    if (typeof runtime.toastPositionCleanup === 'function') {
      try { runtime.toastPositionCleanup(); } catch (error) { /* ignore */ }
    }
    runtime.toastPositionCleanup = null;
  }

  function ensureToastPositionWatchers(stack) {
    if (runtime.toastPositionCleanup) return;
    let raf = 0;
    const sync = () => {
      if (raf) return;
      raf = requestAnimationFrame(() => {
        raf = 0;
        const curStack = getToastStack();
        if (!curStack || !curStack.children.length) {
          stopToastPositionWatchers();
          return;
        }
        positionToastStack(curStack);
      });
    };

    const topDoc = safeTopDoc();
    const topWin = topDoc.defaultView || window;
    topWin.addEventListener('resize', sync, { passive: true });
    topWin.addEventListener('scroll', sync, { passive: true });
    topDoc.addEventListener('fullscreenchange', sync);
    const mos = [];
    webFullscreenBodies().forEach((body) => {
      try {
        const ViewMO = (body.ownerDocument && body.ownerDocument.defaultView && body.ownerDocument.defaultView.MutationObserver) || MutationObserver;
        const mo = new ViewMO(sync);
        mo.observe(body, { attributes: true, attributeFilter: ['class'] });
        mos.push(mo);
      } catch (error) { /* ignore */ }
    });

    runtime.toastPositionCleanup = () => {
      cancelAnimationFrame(raf);
      topWin.removeEventListener('resize', sync);
      topWin.removeEventListener('scroll', sync);
      topDoc.removeEventListener('fullscreenchange', sync);
      mos.forEach((mo) => { try { mo.disconnect(); } catch (error) { /* ignore */ } });
    };
  }

  function getFailToastTimeoutMs(isEmote) {
    if (isEmote) {
      return clamp(Number(runtime.config.emoteFailToastSeconds) || DEFAULT_EMOTE_FAIL_TOAST_SECONDS, 1, 300) * 1000;
    }
    return clamp(Number(runtime.config.sendFailToastSeconds) || DEFAULT_SEND_FAIL_TOAST_SECONDS, 1, 300) * 1000;
  }

  function getFailToastRemainingMs() {
    const st = runtime.failToastState;
    if (st.timer && st.timerStartedAt > 0) {
      return Math.max(0, st.remainingMs - (Date.now() - st.timerStartedAt));
    }
    return Math.max(0, st.remainingMs);
  }

  function updateFailToastProgressVisual() {
    const st = runtime.failToastState;
    if (!st.cardEl || !st.cardEl.isConnected) return;
    const leftMs = getFailToastRemainingMs();
    const totalMs = Math.max(1000, st.totalMs || getFailToastTimeoutMs(false));
    const ratio = clamp(leftMs / totalMs, 0, 1);
    const paused = !!(st.hovering || !st.timer);
    const fill = st.cardEl.querySelector('.blex-toast-progress-bar');
    if (fill) {
      fill.style.transform = 'scaleX(' + ratio.toFixed(4) + ')';
      fill.classList.toggle('is-paused', paused);
    }
    const cd = st.cardEl.querySelector('.blex-toast-cd');
    if (cd) {
      const sec = Math.max(0, Math.ceil(leftMs / 1000));
      cd.textContent = sec + 's';
      cd.classList.toggle('is-paused', paused);
    }
  }

  function stopFailToastProgressLoop() {
    const st = runtime.failToastState;
    if (st.progressRaf) {
      cancelAnimationFrame(st.progressRaf);
      st.progressRaf = 0;
    }
    updateFailToastProgressVisual();
  }

  function startFailToastProgressLoop() {
    const st = runtime.failToastState;
    if (st.progressRaf) {
      cancelAnimationFrame(st.progressRaf);
      st.progressRaf = 0;
    }
    const step = () => {
      st.progressRaf = 0;
      updateFailToastProgressVisual();
      if (st.timer && st.timerStartedAt > 0 && st.cardEl && st.cardEl.isConnected) {
        st.progressRaf = requestAnimationFrame(step);
      }
    };
    step();
  }

  function pauseFailToastTimer() {
    const st = runtime.failToastState;
    if (st.timer) {
      clearTimeout(st.timer);
      st.timer = 0;
      if (st.timerStartedAt > 0) {
        const elapsed = Date.now() - st.timerStartedAt;
        const floorMs = Math.min(1000, st.totalMs || 1000);
        st.remainingMs = Math.max(floorMs, st.remainingMs - elapsed);
        st.timerStartedAt = 0;
      }
    }
    stopFailToastProgressLoop();
  }

  function resumeFailToastTimer() {
    const st = runtime.failToastState;
    if (!st.cardEl || !st.items.length || st.hovering || st.timer) {
      updateFailToastProgressVisual();
      return;
    }
    const waitMs = Math.max(200, st.remainingMs);
    st.remainingMs = waitMs;
    st.timerStartedAt = Date.now();
    st.timer = setTimeout(() => { dismissFailToastCard(false); }, waitMs);
    startFailToastProgressLoop();
  }

  function resetFailToastTimer(durationMs) {
    const st = runtime.failToastState;
    clearTimeout(st.timer);
    st.timer = 0;
    st.timerStartedAt = 0;
    const cur = st.items[st.index];
    const targetMs = Number(durationMs) > 0
      ? Number(durationMs)
      : (cur && cur.durationMs > 0 ? cur.durationMs : getFailToastTimeoutMs(!!(cur && cur.isEmoteFail)));
    st.totalMs = targetMs;
    st.remainingMs = targetMs;
    resumeFailToastTimer();
  }

  function dismissFailToastCard(immediate) {
    const st = runtime.failToastState;
    clearTimeout(st.timer);
    st.timer = 0;
    if (st.progressRaf) {
      cancelAnimationFrame(st.progressRaf);
      st.progressRaf = 0;
    }
    st.timerStartedAt = 0;
    st.totalMs = 0;
    st.remainingMs = 0;
    st.hovering = false;
    st.items.length = 0;
    st.index = 0;
    const card = st.cardEl;
    st.cardEl = null;
    if (!card) return;
    card.classList.remove('is-show');
    const finishRemove = () => {
      try { card.remove(); } catch (error) { /* ignore */ }
      const stack = getToastStack();
      if (!stack || !stack.children.length) stopToastPositionWatchers();
    };
    if (immediate) finishRemove();
    else setTimeout(finishRemove, 180);
  }

  function removeFailToastItemById(itemId) {
    const st = runtime.failToastState;
    const idx = st.items.findIndex((it) => it.id === itemId);
    if (idx < 0) return;
    st.items.splice(idx, 1);
    if (!st.items.length) {
      dismissFailToastCard(false);
      return;
    }
    if (st.index >= st.items.length) st.index = st.items.length - 1;
    if (st.index < 0) st.index = 0;
    const cur = st.items[st.index];
    renderFailToastCard();
    resetFailToastTimer(cur && cur.durationMs);
  }

  function ensureFailToastCard(stack) {
    const st = runtime.failToastState;
    if (st.cardEl && st.cardEl.isConnected && st.cardEl.parentNode === stack) return st.cardEl;
    if (st.cardEl) {
      try { st.cardEl.remove(); } catch (error) { /* ignore */ }
      st.cardEl = null;
    }

    const doc = stack.ownerDocument || document;
    const card = doc.createElement('div');
    card.className = 'blex-toast';
    card.setAttribute('role', 'alert');

    card.addEventListener('mouseenter', () => {
      st.hovering = true;
      pauseFailToastTimer();
    });
    card.addEventListener('mouseleave', () => {
      st.hovering = false;
      resumeFailToastTimer();
    });

    card.addEventListener('click', (event) => {
      const btn = event.target && event.target.closest && event.target.closest('[data-toast-act]');
      if (!btn) return;
      event.preventDefault();
      event.stopPropagation();
      const act = btn.dataset.toastAct;
      const cur = st.items[st.index];

      if (act === 'close') {
        dismissFailToastCard(false);
        return;
      }
      if (act === 'prev') {
        if (st.items.length > 1) {
          st.index = (st.index - 1 + st.items.length) % st.items.length;
          renderFailToastCard();
          resetFailToastTimer(st.items[st.index] && st.items[st.index].durationMs);
        }
        return;
      }
      if (act === 'next') {
        if (st.items.length > 1) {
          st.index = (st.index + 1) % st.items.length;
          renderFailToastCard();
          resetFailToastTimer(st.items[st.index] && st.items[st.index].durationMs);
        }
        return;
      }
      if (!cur) return;

      if (act === 'refill') {
        const res = fillChatInput(cur.text);
        if (res.ok) {
          setStatus(res.truncated ? '已填回输入框（按字数上限截断）' : '已将失败弹幕填回输入框', 'ok');
          removeFailToastItemById(cur.id);
        } else {
          cur.statusText = res.reason || '未找到弹幕输入框';
          cur.statusTone = 'err';
          renderFailToastCard();
        }
        return;
      }
    });

    stack.appendChild(card);
    st.cardEl = card;
    return card;
  }

  function renderFailToastCard() {
    const st = runtime.failToastState;
    const stack = getToastStack();
    if (!stack || !st.items.length) {
      dismissFailToastCard(true);
      return;
    }
    if (st.index >= st.items.length) st.index = st.items.length - 1;
    if (st.index < 0) st.index = 0;

    const card = ensureFailToastCard(stack);
    const cur = st.items[st.index];
    const total = st.items.length;
    const title = '弹幕未发送成功' + (cur.reason ? ' · ' + cur.reason : '');

    const pagerHtml = total > 1
      ? '<div class="blex-toast-pager">' +
          '<button type="button" class="blex-pager-btn" data-toast-act="prev" title="上一条" aria-label="上一条">‹</button>' +
          '<span class="blex-pager-num">' + (st.index + 1) + ' / ' + total + '</span>' +
          '<button type="button" class="blex-pager-btn" data-toast-act="next" title="下一条" aria-label="下一条">›</button>' +
        '</div>'
      : '';

    const feedbackHtml = cur.statusText
      ? '<div class="blex-toast-feedback" data-tone="' + escapeHtml(cur.statusTone || 'info') + '">' +
          '<span>' + escapeHtml(cur.statusText) + '</span>' +
        '</div>'
      : '';

    const actionsHtml = cur.isEmoteFail
      ? ''
      : '<div class="blex-toast-actions">' +
          '<button type="button" class="blex-toast-btn blex-toast-btn-refill" data-toast-act="refill">' + UI_ICONS.refill + '<span>填回输入框</span></button>' +
        '</div>';

    const leftSecInit = Math.max(0, Math.ceil(getFailToastRemainingMs() / 1000));
    card.classList.toggle('is-emote-only', !!cur.isEmoteFail);
    card.innerHTML =
      '<div class="blex-toast-progress" aria-hidden="true"><div class="blex-toast-progress-bar"></div></div>' +
      pagerHtml +
      '<div class="blex-toast-top">' +
        '<span class="blex-toast-ico">' + UI_ICONS.alert + '</span>' +
        '<span class="blex-toast-title" title="' + escapeHtml(title) + '">' + escapeHtml(title) + '</span>' +
        '<span class="blex-toast-cd" title="自动关闭倒计时（悬停可暂停）">' + leftSecInit + 's</span>' +
        '<button type="button" class="blex-toast-x" data-toast-act="close" aria-label="关闭提示">' + UI_ICONS.close + '</button>' +
      '</div>' +
      '<div class="blex-toast-msg" title="' + escapeHtml(cur.text) + '">「' + escapeHtml(cur.text) + '」</div>' +
      actionsHtml +
      feedbackHtml;

    updateFailToastProgressVisual();
    positionToastStack(stack);
    ensureToastPositionWatchers(stack);
    requestAnimationFrame(() => {
      positionToastStack(stack);
      card.classList.add('is-show');
    });
  }

  function showSendFailToast(text, reason, opts) {
    const cleanText = normalizeText(text);
    if (!cleanText) return;
    if (!isTopFrame()) {
      const b = topBridge();
      if (b && b.showSendFailToast) {
        try { b.showSendFailToast(cleanText, reason, opts || null); return; } catch (error) { /* fallback */ }
      }
    }
    const stack = getToastStack();
    if (!stack) return;
    hideToastOpacityPreview(true);

    const st = runtime.failToastState;
    const now = Date.now();
    if (st.lastKey === cleanText && now - (st.lastAt || 0) < 2000) return;
    st.lastKey = cleanText;
    st.lastAt = now;

    const emoteFail = isEmoticonFail(cleanText, reason, !!(opts && opts.emoticon));
    const durationMs = getFailToastTimeoutMs(emoteFail);
    st.items.unshift({
      id: ++st.seq,
      text: cleanText,
      reason: String(reason || ''),
      isEmoteFail: emoteFail,
      durationMs: durationMs,
      at: now,
      statusText: '',
      statusTone: ''
    });
    if (st.items.length > 20) st.items.length = 20;
    st.index = 0;

    st.totalMs = durationMs;
    st.remainingMs = durationMs;
    renderFailToastCard();
    resetFailToastTimer(durationMs);
  }

  function buildToastCss() {
    return [
      '.blex-toast-stack{position:fixed;left:50%;bottom:72px;transform:translateX(-50%);z-index:2147483647;display:flex;flex-direction:column;align-items:center;gap:8px;width:max-content;max-width:min(340px,calc(100vw - 24px));pointer-events:none;visibility:visible!important;--blex-toast-alpha:.5;--blex-toast-alpha-active:.88}',
      // 纯半透明（无模糊效果），多条通过上方翻页切换，操作按钮直接内嵌
      '.blex-toast{position:relative;overflow:hidden;display:flex;flex-direction:column;gap:7px;width:min(316px,calc(100vw - 24px));max-width:100%;padding:11px 11px 10px;border-radius:10px;background:rgba(196,30,42,var(--blex-toast-alpha,.5));border:1px solid rgba(255,255,255,.28);color:#fff;box-shadow:0 8px 20px rgba(24,25,28,.2);pointer-events:auto;user-select:none;opacity:0;transform:translate3d(0,8px,0);transition:opacity .18s ease,transform .2s cubic-bezier(.22,1,.36,1),background-color .14s ease}',
      '.blex-toast:hover{background:rgba(182,24,36,var(--blex-toast-alpha-active,.88))}',
      '.blex-toast.is-show{opacity:1;transform:translate3d(0,0,0)}',
      '.blex-toast.is-preview{pointer-events:none}',
      '.blex-toast-progress{position:absolute;top:0;left:0;right:0;height:3px;background:rgba(255,255,255,.16);pointer-events:none;overflow:hidden}',
      '.blex-toast-progress-bar{width:100%;height:100%;background:rgba(255,255,255,.9);transform-origin:left center;transform:scaleX(1);will-change:transform}',
      '.blex-toast-progress-bar.is-paused{background:rgba(253,224,71,.92)}',
      '.blex-toast-cd{flex-shrink:0;padding:1px 5px;border-radius:99px;background:rgba(0,0,0,.2);color:rgba(255,255,255,.92);font-size:10.5px;font-weight:600;line-height:1.35;font-variant-numeric:tabular-nums}',
      '.blex-toast-cd.is-paused{background:rgba(245,158,11,.35);color:#fef08a}',
      '.blex-toast-pager{display:flex;align-items:center;justify-content:center;gap:10px;padding-bottom:5px;border-bottom:1px solid rgba(255,255,255,.18)}',
      '.blex-pager-btn{display:grid;place-items:center;width:24px;height:22px;padding:0;border:1px solid rgba(255,255,255,.32);border-radius:6px;background:rgba(255,255,255,.14);color:#fff;font-size:15px;font-weight:700;line-height:1;cursor:pointer;transition:background-color .14s ease,border-color .14s ease}',
      '.blex-pager-btn:hover{background:rgba(255,255,255,.28);border-color:rgba(255,255,255,.55)}',
      '.blex-pager-num{min-width:44px;text-align:center;font-size:12px;font-weight:600;color:rgba(255,255,255,.96);font-variant-numeric:tabular-nums}',
      '.blex-toast-top{display:flex;align-items:center;gap:6px;min-width:0}',
      '.blex-toast-ico{display:grid;place-items:center;width:16px;height:16px;flex-shrink:0;color:#fff}',
      '.blex-toast-ico svg{width:16px;height:16px;fill:none;stroke:currentColor;stroke-width:2;stroke-linecap:round;stroke-linejoin:round}',
      '.blex-toast-title{font-size:12px;font-weight:600;line-height:1.3;color:rgba(255,255,255,.96);white-space:nowrap;overflow:hidden;text-overflow:ellipsis;min-width:0;flex:1}',
      '.blex-toast-x{display:grid;place-items:center;width:22px;height:22px;padding:0;margin:-2px -3px -2px 0;border:0;border-radius:6px;background:transparent;color:rgba(255,255,255,.88);cursor:pointer;flex-shrink:0;transition:background-color .14s ease,color .14s ease}',
      '.blex-toast-x:hover{background:rgba(255,255,255,.2);color:#fff}',
      '.blex-toast-x svg{width:14px;height:14px;fill:none;stroke:currentColor;stroke-width:2;stroke-linecap:round;stroke-linejoin:round}',
      '.blex-toast-msg{font-size:13px;font-weight:500;line-height:1.4;color:#fff;word-break:break-word;display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical;overflow:hidden;user-select:text}',
      '.blex-toast-actions{display:grid;grid-template-columns:1fr;gap:8px;margin-top:1px}',
      '.blex-toast-btn{display:inline-flex;align-items:center;justify-content:center;gap:5px;height:32px;padding:0 10px;border-radius:7px;border:1px solid rgba(255,255,255,.36);background:rgba(255,255,255,.16);color:#fff;font-size:12.5px;font-weight:600;cursor:pointer;white-space:nowrap;transition:background-color .14s ease,border-color .14s ease}',
      '.blex-toast-btn svg{width:14px;height:14px;flex-shrink:0;fill:none;stroke:currentColor;stroke-width:2;stroke-linecap:round;stroke-linejoin:round}',
      '.blex-toast-btn:hover:not(:disabled){background:rgba(255,255,255,.28);border-color:rgba(255,255,255,.6)}',
      '.blex-toast-btn:disabled{opacity:.65;cursor:not-allowed}',
      '.blex-toast-feedback{padding:5px 8px;border-radius:6px;background:rgba(0,0,0,.28);color:#fff;font-size:11.5px;line-height:1.4;word-break:break-word}',
      '.blex-toast-feedback[data-tone="err"]{background:rgba(0,0,0,.42);color:#ffe2e4}',

      // 分批串行发送轻量进度条（纯半透明，无模糊）
      '.blex-batch-bar{display:flex;align-items:center;gap:8px;max-width:100%;padding:7px 10px 7px 12px;border-radius:99px;background:rgba(24,27,34,var(--blex-toast-alpha,.5));border:1px solid rgba(255,255,255,.24);color:#fff;font-size:12px;line-height:1.3;box-shadow:0 8px 20px rgba(0,0,0,.22);pointer-events:auto;transition:background-color .14s ease}',
      '.blex-batch-bar:hover{background:rgba(24,27,34,var(--blex-toast-alpha-active,.88))}',
      '.blex-batch-text{white-space:nowrap;overflow:hidden;text-overflow:ellipsis;max-width:240px;font-variant-numeric:tabular-nums}',
      '.blex-batch-stop{height:24px;padding:0 9px;border:1px solid rgba(255,255,255,.32);border-radius:99px;background:rgba(255,255,255,.14);color:#fff;font-size:11.5px;font-weight:600;cursor:pointer;flex-shrink:0;transition:background-color .14s ease,border-color .14s ease}',
      '.blex-batch-stop:hover{background:#cf222e;border-color:#cf222e}',

      // 分批失败手动编辑确认框（常驻待决策，纯半透明无模糊）
      '.blex-popconfirm{width:min(332px,calc(100vw - 24px));padding:11px 12px;border-radius:12px;background:rgba(24,27,34,var(--blex-toast-alpha,.5));border:1px solid rgba(255,255,255,.24);color:#fff;box-shadow:0 14px 36px rgba(0,0,0,.32);pointer-events:auto;opacity:0;transform:translate3d(0,8px,0);transition:opacity .18s ease,transform .2s cubic-bezier(.22,1,.36,1),background-color .14s ease}',
      '.blex-popconfirm.is-show{opacity:1;transform:translate3d(0,0,0)}',
      '.blex-popconfirm:hover,.blex-popconfirm:focus-within{background:rgba(24,27,34,var(--blex-toast-alpha-active,.9))}',
      '.blex-pop-head{display:flex;align-items:center;gap:6px;margin-bottom:6px}',
      '.blex-pop-ico{display:grid;place-items:center;width:16px;height:16px;color:#ffb243;flex-shrink:0}',
      '.blex-pop-ico svg{width:16px;height:16px;fill:none;stroke:currentColor;stroke-width:2;stroke-linecap:round;stroke-linejoin:round}',
      '.blex-pop-title{font-size:12px;font-weight:600;color:#fff;flex:1;min-width:0;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}',
      '.blex-pop-orig{margin-bottom:8px;padding:5px 8px;border-radius:6px;background:rgba(255,255,255,.12);color:rgba(255,255,255,.82);font-size:11.5px;line-height:1.4;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}',
      '.blex-pop-orig s{color:rgba(255,255,255,.76)}',
      '.blex-pop-edit-wrap{display:flex;flex-direction:column;gap:4px;margin-bottom:8px}',
      '.blex-pop-edit-head{display:flex;align-items:center;justify-content:space-between;gap:8px;font-size:11px;color:rgba(255,255,255,.86)}',
      '.blex-pop-units{font-variant-numeric:tabular-nums;color:rgba(255,255,255,.8)}',
      '.blex-pop-units.is-over{color:#ff7b72;font-weight:600}',
      '.blex-pop-ta{width:100%;min-height:48px;padding:6px 8px;border-radius:7px;border:1px solid rgba(255,255,255,.28);background:rgba(0,0,0,.38);color:#fff;font-size:12.5px;line-height:1.45;resize:vertical;outline:none;transition:border-color .14s ease,background-color .14s ease}',
      '.blex-pop-ta:focus{border-color:#00aeec;background:rgba(0,0,0,.52)}',
      '.blex-pop-ta::placeholder{color:rgba(255,255,255,.55)}',
      '.blex-pop-msg{margin-bottom:8px;padding:5px 8px;border-radius:6px;background:rgba(255,255,255,.14);color:rgba(255,255,255,.94);font-size:11.5px;line-height:1.4;word-break:break-word}',
      '.blex-pop-msg[data-tone="err"]{background:rgba(207,34,46,.36);color:#ffd2d5}',
      '.blex-pop-actions{display:grid;grid-template-columns:1.25fr 1fr 1fr;gap:6px}',
      '.blex-pop-btn{display:inline-flex;align-items:center;justify-content:center;gap:4px;height:30px;padding:0 8px;border-radius:7px;border:1px solid rgba(255,255,255,.26);background:rgba(255,255,255,.12);color:#fff;font-size:12px;font-weight:500;cursor:pointer;white-space:nowrap;transition:background-color .14s ease,border-color .14s ease}',
      '.blex-pop-btn svg{width:13px;height:13px;flex-shrink:0;fill:none;stroke:currentColor;stroke-width:1.9;stroke-linecap:round;stroke-linejoin:round}',
      '.blex-pop-btn:hover:not(:disabled){background:rgba(255,255,255,.22)}',
      '.blex-pop-btn:disabled{opacity:.55;cursor:not-allowed}',
      '.blex-pop-btn-primary{border-color:#00aeec;background:#00aeec;color:#fff;font-weight:600}',
      '.blex-pop-btn-primary:hover:not(:disabled){background:#009cd6;border-color:#009cd6}',
      '.blex-pop-btn-ghost{background:rgba(255,255,255,.08);border-color:rgba(255,255,255,.18);color:rgba(255,255,255,.9)}',
      '.blex-pop-btn-danger{background:rgba(207,34,46,.3);border-color:rgba(255,120,128,.38);color:#ffd9dc}',
      '.blex-pop-btn-danger:hover:not(:disabled){background:rgba(207,34,46,.56);border-color:rgba(255,120,128,.65)}',

      '.blex-spin{display:inline-block;width:12px;height:12px;border-radius:50%;border:2px solid currentColor;border-right-color:transparent;animation:blex-spin .7s linear infinite;flex-shrink:0}',
      '@keyframes blex-spin{to{transform:rotate(360deg)}}',
      '@media (prefers-reduced-motion:reduce){.blex-toast,.blex-popconfirm{transition:none!important}.blex-spin{animation:none!important}}'
    ].join('\n');
  }

  function buildShadowCss() {
    return [
      ':host{all:initial;font-family:-apple-system,BlinkMacSystemFont,"PingFang SC","Hiragino Sans GB","Microsoft YaHei","Segoe UI",sans-serif;color:#18191c}',
      '*,*::before,*::after{box-sizing:border-box}',
      'button,input,textarea,select{font:inherit;color:inherit}',
      '[hidden]{display:none!important}',

      '.blex-drag-shield{position:fixed;inset:0;z-index:2147483646;pointer-events:auto;cursor:grabbing;user-select:none;background:transparent}',

      // 悬浮球（可拖动 + 松手吸附左右边缘；常规直播间融入右侧栏时自动隐藏）
      '.blex-fab-dock{position:fixed;top:0;left:0;z-index:2147483647;display:flex;flex-direction:column;align-items:center;gap:8px;pointer-events:auto;visibility:visible!important;user-select:none;touch-action:none}',
      '.blex-fab-dock.is-docked{display:none!important}',
      '.blex-fab-dock.is-snapping{transition:transform .24s cubic-bezier(.22,1,.36,1)}',
      '.blex-fab-dock.is-dragging .blex-fab{cursor:grabbing;box-shadow:0 14px 30px rgba(24,25,28,.24)}',
      '.blex-fab-dock.is-dragging .blex-fab-inner{transform:scale(1.06)}',
      '.blex-fab-dock.is-dragging .blex-fab-tip{opacity:0!important}',
      '.blex-fab{position:relative;width:46px;height:46px;padding:0;border:0;border-radius:14px;background:#16a34a;color:#fff;cursor:grab;pointer-events:auto;user-select:none;touch-action:none;display:grid;place-items:center;box-shadow:0 6px 18px rgba(22,163,74,.34),0 2px 6px rgba(24,25,28,.12);transition:background-color .16s ease,box-shadow .16s ease,color .16s ease,border-color .16s ease}',
      '.blex-fab:hover{background:#15803d;box-shadow:0 8px 22px rgba(22,163,74,.4),0 3px 8px rgba(24,25,28,.14)}',
      '.blex-fab:focus-visible{outline:none;box-shadow:0 0 0 3px rgba(22,163,74,.35),0 6px 18px rgba(22,163,74,.3)}',
      '.blex-fab-main.is-open{background:#fff;color:#15803d;border:1.5px solid #16a34a;box-shadow:0 8px 22px rgba(24,25,28,.16)}',
      '.blex-fab-main.is-open:hover{background:#f0fdf4}',
      '.blex-fab-inner{display:grid;place-items:center;width:22px;height:22px;transition:transform .14s ease}',
      '.blex-fab-inner svg{width:22px;height:22px;fill:none;stroke:currentColor;stroke-width:1.9;stroke-linecap:round;stroke-linejoin:round}',
      '.blex-fab-tip{position:absolute;top:50%;transform:translateY(-50%);white-space:nowrap;padding:5px 9px;border-radius:7px;background:#18191c;color:#fff;font-size:12px;line-height:1.2;pointer-events:none;opacity:0;transition:opacity .15s ease;box-shadow:0 4px 12px rgba(0,0,0,.18)}',
      '.blex-fab-dock[data-side="right"] .blex-fab-tip{right:calc(100% + 10px)}',
      '.blex-fab-dock[data-side="left"] .blex-fab-tip{left:calc(100% + 10px)}',
      '.blex-fab:hover .blex-fab-tip{opacity:1}',

      // 宽屏双栏浮动设置窗（固定 B 站浅色）
      '.blex-win{position:fixed;top:0;left:0;z-index:2147483647;width:min(680px,calc(100vw - 24px));height:min(556px,calc(100vh - 24px));display:flex;flex-direction:column;overflow:hidden;border-radius:14px;background:#fff;border:1px solid #dcdfe4;box-shadow:0 20px 54px rgba(24,25,28,.16),0 4px 14px rgba(24,25,28,.06);pointer-events:auto;visibility:visible;opacity:0;transition:opacity .15s ease}',
      '.blex-win.is-open{opacity:1}',
      '.blex-win.is-dragging{box-shadow:0 26px 64px rgba(24,25,28,.22),0 6px 18px rgba(24,25,28,.08);user-select:none}',
      '.blex-win.is-repositioning{transition:transform .22s cubic-bezier(.22,1,.36,1),opacity .15s ease}',

      // 窗口标题栏
      '.blex-win-head{display:flex;align-items:center;justify-content:space-between;gap:12px;height:48px;padding:0 12px 0 14px;background:#fff;border-bottom:1px solid #e7e9ec;cursor:grab;user-select:none;flex-shrink:0}',
      '.blex-win.is-dragging .blex-win-head{cursor:grabbing}',
      '.blex-head-left,.blex-head-right{display:flex;align-items:center;gap:8px;min-width:0}',
      '.blex-grip{display:grid;place-items:center;width:14px;height:14px;color:#b2b7be;flex-shrink:0}',
      '.blex-grip svg{width:14px;height:14px}',
      '.blex-brand-mark{display:grid;place-items:center;width:24px;height:24px;border-radius:7px;background:rgba(0,174,236,.12);color:#0095cc;flex-shrink:0}',
      '.blex-brand-mark svg{width:16px;height:16px;fill:none;stroke:currentColor;stroke-width:1.9;stroke-linecap:round;stroke-linejoin:round}',
      '.blex-win-title{font-size:14px;font-weight:600;color:#18191c;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}',
      '.blex-ver{padding:1px 6px;border-radius:99px;background:#f1f3f6;color:#61666d;font-size:11px;font-weight:500;font-variant-numeric:tabular-nums}',
      '.blex-room-pill{display:inline-flex;align-items:center;gap:6px;height:24px;padding:0 9px;border-radius:99px;background:#f1f3f6;color:#4e5359;font-size:12px;font-weight:500;white-space:nowrap;font-variant-numeric:tabular-nums}',
      '.blex-icon-btn{display:grid;place-items:center;width:28px;height:28px;padding:0;border:0;border-radius:7px;background:transparent;color:#61666d;cursor:pointer;transition:background-color .14s ease,color .14s ease}',
      '.blex-icon-btn:hover{background:#f1f3f6;color:#18191c}',
      '.blex-icon-btn:focus-visible{outline:none;box-shadow:0 0 0 2px rgba(0,174,236,.35)}',
      '.blex-icon-btn svg{width:16px;height:16px;fill:none;stroke:currentColor;stroke-width:1.8;stroke-linecap:round;stroke-linejoin:round}',

      // 主体双栏
      '.blex-win-main{display:grid;grid-template-columns:164px minmax(0,1fr);flex:1;min-height:0;overflow:hidden}',

      // 左侧导航栏
      '.blex-nav{display:flex;flex-direction:column;justify-content:space-between;gap:12px;padding:12px 10px;background:#f6f7f9;border-right:1px solid #e7e9ec;overflow-y:auto}',
      '.blex-nav-list{display:flex;flex-direction:column;gap:4px}',
      '.blex-nav-btn{display:flex;align-items:center;gap:9px;width:100%;height:36px;padding:0 10px;border:0;border-radius:8px;background:transparent;color:#4e5359;font-size:13px;font-weight:500;text-align:left;cursor:pointer;transition:background-color .14s ease,color .14s ease}',
      '.blex-nav-btn svg{width:16px;height:16px;flex-shrink:0;fill:none;stroke:currentColor;stroke-width:1.8;stroke-linecap:round;stroke-linejoin:round}',
      '.blex-nav-btn span:first-of-type{flex:1;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}',
      '.blex-nav-btn:hover{background:#ebedf0;color:#18191c}',
      '.blex-nav-btn.is-active{background:rgba(0,174,236,.12);color:#007eb3;font-weight:600}',
      '.blex-nav-btn:focus-visible{outline:none;box-shadow:0 0 0 2px rgba(0,174,236,.35)}',
      '.blex-nav-dot{width:7px;height:7px;border-radius:50%;background:transparent;flex-shrink:0}',
      '.blex-nav-dot.is-on{background:#12b76a}',
      '.blex-nav-dot.is-dirty{background:#f59e0b}',
      '.blex-nav-count{min-width:18px;height:18px;padding:0 5px;border-radius:99px;background:#e3e5e7;color:#4e5359;font-size:11px;font-weight:600;line-height:18px;text-align:center;font-variant-numeric:tabular-nums}',
      '.blex-nav-count.is-queue{background:#00aeec;color:#fff}',

      // 右侧内容区
      '.blex-content{min-height:0;overflow-y:auto;padding:16px 20px 22px;background:#fff;scrollbar-width:thin;scrollbar-color:#cfd4da transparent}',
      '.blex-content::-webkit-scrollbar,.blex-log::-webkit-scrollbar{width:6px;height:6px}',
      '.blex-content::-webkit-scrollbar-thumb,.blex-log::-webkit-scrollbar-thumb{background:#cfd4da;border-radius:99px}',
      '.blex-content::-webkit-scrollbar-thumb:hover,.blex-log::-webkit-scrollbar-thumb:hover{background:#aeb5bd}',
      '.blex-pane{display:flex;flex-direction:column;gap:0}',
      '.blex-pane-logs,.blex-pane-sc{height:100%;min-height:0}',
      '.blex-sec-title{margin:18px 0 8px;font-size:13px;font-weight:600;color:#18191c;line-height:1.4}',
      '.blex-pane>.blex-sec-title:first-child{margin-top:0}',
      '.blex-pane-tip{margin:0 0 12px;padding:9px 12px;border-radius:8px;background:#f6f7f9;color:#4e5359;font-size:12px;line-height:1.5}',

      // 设置分组与行
      '.blex-group{border:1px solid #e7e9ec;border-radius:10px;background:#fff;overflow:hidden}',
      '.blex-item{display:flex;align-items:center;justify-content:space-between;gap:14px;padding:11px 14px;border-bottom:1px solid #f1f2f5}',
      '.blex-item:last-child{border-bottom:0}',
      '.blex-item-stack{display:block}',
      '.blex-item-info{display:flex;flex-direction:column;gap:2px;min-width:0}',
      '.blex-item-title{font-size:13px;font-weight:500;color:#18191c;line-height:1.35}',
      '.blex-item-desc{font-size:12px;color:#61666d;line-height:1.4}',
      '.blex-item-ctrl{display:flex;align-items:center;gap:10px;flex-shrink:0}',

      // 自定义 Switch
      '.blex-switch{position:relative;display:inline-flex;align-items:center;flex-shrink:0;cursor:pointer}',
      '.blex-switch input{position:absolute;opacity:0;width:1px;height:1px;margin:0}',
      '.blex-switch-track{position:relative;width:38px;height:22px;border-radius:99px;background:#d2d6dc;transition:background-color .18s ease}',
      '.blex-switch-track::after{content:"";position:absolute;top:2px;left:2px;width:18px;height:18px;border-radius:50%;background:#fff;box-shadow:0 1px 3px rgba(0,0,0,.18);transition:transform .18s cubic-bezier(.22,1,.36,1)}',
      '.blex-switch input:checked+.blex-switch-track{background:#00aeec}',
      '.blex-switch input:checked+.blex-switch-track::after{transform:translateX(16px)}',
      '.blex-switch input:focus-visible+.blex-switch-track{box-shadow:0 0 0 3px rgba(0,174,236,.32)}',

      // 滑块（透明度设置）
      '.blex-slider-wrap{display:flex;align-items:center;gap:10px;width:186px;flex-shrink:0}',
      '.blex-range{-webkit-appearance:none;appearance:none;flex:1;height:5px;border-radius:99px;background:linear-gradient(90deg,#00aeec 0%,#00aeec var(--pct,50%),#e3e5e7 var(--pct,50%),#e3e5e7 100%);cursor:pointer;outline:none}',
      '.blex-range::-webkit-slider-thumb{-webkit-appearance:none;appearance:none;width:16px;height:16px;border-radius:50%;background:#fff;border:2px solid #00aeec;box-shadow:0 1px 4px rgba(0,0,0,.16);transition:transform .12s ease}',
      '.blex-range::-webkit-slider-thumb:hover{transform:scale(1.1)}',
      '.blex-range::-moz-range-thumb{width:16px;height:16px;border-radius:50%;background:#fff;border:2px solid #00aeec;box-shadow:0 1px 4px rgba(0,0,0,.16)}',
      '.blex-range:focus-visible{box-shadow:0 0 0 3px rgba(0,174,236,.28)}',
      '.blex-slider-val{min-width:40px;text-align:right;font-size:12.5px;font-weight:600;color:#18191c;font-variant-numeric:tabular-nums}',

      // 表单控件
      '.blex-field{display:grid;gap:5px}',
      '.blex-label{display:flex;align-items:center;justify-content:space-between;gap:8px;font-size:12px;font-weight:500;color:#4e5359}',
      '.blex-label-right{display:inline-flex;align-items:center;gap:6px}',
      '.blex-count{font-size:11px;color:#757b82;font-variant-numeric:tabular-nums}',
      '.blex-dirty-tag{display:none;padding:1px 6px;border-radius:99px;background:#fff4df;color:#b26200;font-size:10.5px;font-weight:600}',
      '.blex-field.is-dirty .blex-dirty-tag{display:inline-block}',
      '.blex-input,.blex-textarea,.blex-select{width:100%;border:1px solid #dcdfe4;border-radius:8px;padding:7px 10px;background:#fff;color:#18191c;font-size:12.5px;line-height:1.5;transition:border-color .14s ease,box-shadow .14s ease}',
      '.blex-select{cursor:pointer}',
      '.blex-textarea{resize:vertical;min-height:66px}',
      '.blex-input:focus,.blex-textarea:focus,.blex-select:focus{outline:none;border-color:#00aeec;box-shadow:0 0 0 3px rgba(0,174,236,.16)}',
      '.blex-field.is-dirty .blex-input,.blex-field.is-dirty .blex-textarea,.blex-field.is-dirty .blex-select,.blex-item.is-dirty .blex-input{border-color:#e69b28}',
      '.blex-item.is-dirty .blex-dirty-tag{display:inline-block}',
      '.blex-inline-num{display:inline-flex;align-items:center;gap:6px;flex-shrink:0}',
      '.blex-input-sm{width:76px;padding:5px 8px;text-align:right;font-variant-numeric:tabular-nums}',
      '.blex-unit{font-size:12px;color:#61666d;white-space:nowrap}',
      '.blex-help{font-size:11.5px;color:#61666d;line-height:1.45}',

      // 折叠模块卡片（屏蔽管理）
      '.blex-card{border:1px solid #e7e9ec;border-radius:10px;background:#fff;margin-bottom:10px;overflow:hidden;transition:border-color .16s ease}',
      '.blex-card:last-child{margin-bottom:0}',
      '.blex-card.is-enabled{border-color:#b7e7fa}',
      '.blex-card-head{display:flex;align-items:center;justify-content:space-between;gap:10px;padding:10px 14px}',
      '.blex-card-toggle{display:flex;align-items:center;gap:8px;flex:1;min-width:0;padding:0;border:0;background:transparent;text-align:left;cursor:pointer}',
      '.blex-card-toggle:focus-visible{outline:none;box-shadow:0 0 0 2px rgba(0,174,236,.35);border-radius:6px}',
      '.blex-card-chevron{display:grid;place-items:center;width:18px;height:18px;color:#757b82;flex-shrink:0;transition:transform .16s ease}',
      '.blex-card-chevron svg{width:15px;height:15px;fill:none;stroke:currentColor;stroke-width:2;stroke-linecap:round;stroke-linejoin:round}',
      '.blex-card.is-expanded .blex-card-chevron{transform:rotate(180deg);color:#007eb3}',
      '.blex-card-meta{display:flex;flex-direction:column;gap:2px;min-width:0}',
      '.blex-card-title-row{display:flex;align-items:center;gap:6px}',
      '.blex-card-title{font-size:13px;font-weight:600;color:#18191c}',
      '.blex-tag{padding:1px 6px;border-radius:99px;background:#fff4df;color:#a15c00;font-size:10.5px;font-weight:600}',
      '.blex-card-sub{font-size:12px;color:#61666d;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}',
      '.blex-card.is-enabled .blex-card-sub{color:#007eb3}',
      '.blex-card-body{padding:12px 14px;background:#fafbfc;border-top:1px solid #eef0f3;display:grid;gap:10px}',

      // 筛选胶囊
      '.blex-filter-group{display:flex;align-items:center;gap:6px;flex-wrap:wrap}',
      '.blex-chip{height:28px;padding:0 10px;border:1px solid #dcdfe4;border-radius:99px;background:#fff;color:#4e5359;font-size:12px;cursor:pointer;display:inline-flex;align-items:center;gap:4px;transition:all .14s ease}',
      '.blex-chip em{font-style:normal;font-size:11px;color:#757b82;font-variant-numeric:tabular-nums}',
      '.blex-chip:hover{border-color:#8fd9f6;color:#007eb3;background:#f0faff}',
      '.blex-chip.is-active{border-color:#00aeec;background:rgba(0,174,236,.12);color:#007eb3;font-weight:600}',
      '.blex-chip.is-active em{color:#007eb3}',

      // 发送记录页
      '.blex-meta-strip{display:grid;grid-template-columns:repeat(3,1fr);gap:8px;margin-bottom:10px;flex-shrink:0}',
      '.blex-meta-cell{padding:9px 12px;border:1px solid #e7e9ec;border-radius:9px;background:#fafbfc;display:flex;flex-direction:column;gap:2px}',
      '.blex-meta-k{font-size:11px;color:#61666d}',
      '.blex-meta-v{font-size:13px;font-weight:600;color:#18191c;font-variant-numeric:tabular-nums}',
      '.blex-meta-v.is-ok{color:#0e7a43}',
      '.blex-log-cache-bar{display:flex;align-items:center;justify-content:space-between;gap:8px;flex-wrap:wrap;padding:6px 10px;margin-bottom:8px;border:1px solid #e7e9ec;border-radius:8px;background:#fafbfc;flex-shrink:0}',
      '.blex-log-cache-info{font-size:12px;color:#61666d;font-variant-numeric:tabular-nums}',
      '.blex-log-limit-ctrl{display:inline-flex;align-items:center;gap:6px;font-size:12px;color:#4e5359;white-space:nowrap}',
      '.blex-input-xs{width:68px;height:26px;padding:3px 7px;text-align:right;font-size:12px;font-variant-numeric:tabular-nums}',
      '.blex-log-toolbar{display:flex;align-items:center;justify-content:space-between;gap:8px;flex-wrap:wrap;margin-bottom:10px;flex-shrink:0}',
      '.blex-log-ops{display:flex;align-items:center;gap:6px}',
      '.blex-log{flex:1;min-height:160px;overflow-y:auto;border:1px solid #e7e9ec;border-radius:10px;background:#fafbfc;padding:6px}',
      '.blex-log-empty{padding:36px 18px;text-align:center;color:#61666d;font-size:12.5px;line-height:1.6}',
      '.blex-log-item{display:grid;grid-template-columns:auto minmax(0,1fr) auto;gap:8px;align-items:center;padding:7px 8px;border-radius:7px;font-size:12.5px;line-height:1.35}',
      '.blex-log-item:nth-child(even){background:rgba(24,25,28,.025)}',
      '.blex-log-time{min-width:56px;color:#757b82;font-size:11.5px;font-variant-numeric:tabular-nums;white-space:nowrap}',
      '.blex-log-text{overflow:hidden;text-overflow:ellipsis;white-space:nowrap;color:#18191c}',
      '.blex-log-right{display:inline-flex;align-items:center;gap:6px;flex-shrink:0}',
      '.blex-log-pill{padding:2px 8px;border-radius:99px;font-size:11px;font-weight:500;white-space:nowrap;max-width:140px;overflow:hidden;text-overflow:ellipsis}',
      '.blex-log-ok .blex-log-pill{background:#ecf9f2;color:#0e7a43}',
      '.blex-log-wait .blex-log-pill,.blex-log-pending .blex-log-pill,.blex-log-queue .blex-log-pill{background:#fff7e8;color:#a15c00}',
      '.blex-log-noreflow .blex-log-pill,.blex-log-fail .blex-log-pill{background:#fef0f1;color:#c92a37}',

      // SC 历史独立标签页
      '.blex-meta-v.is-sc-sum{color:#b45309}',
      '.blex-sc-panel-toolbar{display:flex;align-items:center;justify-content:space-between;gap:8px;flex-wrap:wrap;margin-bottom:10px;flex-shrink:0}',
      '.blex-sc-panel-search{flex:1;min-width:160px;height:30px;font-size:12px}',
      '.blex-btn.is-armed{background:#fef0f1!important;border-color:#f5c2c7!important;color:#c92a37!important;font-weight:600}',
      '.blex-sc-panel-list{flex:1;min-height:160px;overflow-y:auto;border:1px solid #e7e9ec;border-radius:10px;background:#f7f8fa;padding:8px;display:flex;flex-direction:column;gap:8px;scrollbar-width:thin;scrollbar-color:#cfd4da transparent}',
      '.blex-sc-panel-list::-webkit-scrollbar{width:6px}',
      '.blex-sc-panel-list::-webkit-scrollbar-thumb{background:#cfd4da;border-radius:99px}',
      '.blex-sch-row{padding:9px 11px;border-radius:9px;background:#fff;border:1px solid #e7e9ec;border-left:4px solid var(--sc-color,#2a60b2);display:flex;flex-direction:column;gap:6px}',
      '.blex-sch-row-head{display:flex;align-items:center;justify-content:space-between;gap:8px;flex-wrap:wrap}',
      '.blex-sch-row-user{display:flex;align-items:baseline;gap:7px;min-width:0;flex:1;flex-wrap:wrap}',
      '.blex-sch-row-uname{font-size:13px;font-weight:700;color:#18191c}',
      '.blex-sch-row-uid{font-size:11px;color:#8a9099;font-family:ui-monospace,SFMono-Regular,Consolas,monospace;font-variant-numeric:tabular-nums}',
      '.blex-sch-row-time{font-size:11.5px;color:#61666d;font-variant-numeric:tabular-nums}',
      '.blex-sch-row-right{display:inline-flex;align-items:center;gap:6px;flex-shrink:0}',
      '.blex-sch-row-price{padding:2px 8px;border-radius:99px;background:var(--sc-color,#2a60b2);color:#fff;font-size:11.5px;font-weight:700;font-variant-numeric:tabular-nums;line-height:16px}',
      '.blex-sch-row-btn{height:22px;padding:0 8px;border:1px solid #dcdfe4;border-radius:6px;background:#fafbfc;color:#4e5359;font-size:11px;font-weight:500;cursor:pointer;transition:all .12s ease}',
      '.blex-sch-row-btn:hover{border-color:#00aeec;background:#f0faff;color:#007eb3}',
      '.blex-sch-row-msg{font-size:13px;line-height:1.55;color:#18191c;word-break:break-word;white-space:pre-wrap;user-select:text}',
      '.blex-sch-row-trans{font-size:12px;line-height:1.45;color:#61666d;padding-top:4px;border-top:1px dashed #eceff3;word-break:break-word}',

      // 通用按钮与页脚
      '.blex-btn{display:inline-flex;align-items:center;justify-content:center;gap:5px;height:30px;padding:0 12px;border-radius:8px;border:1px solid #dcdfe4;background:#fff;color:#18191c;font-size:12.5px;font-weight:500;cursor:pointer;white-space:nowrap;transition:all .14s ease}',
      '.blex-btn svg{width:14px;height:14px;fill:none;stroke:currentColor;stroke-width:1.8;stroke-linecap:round;stroke-linejoin:round}',
      '.blex-btn:hover:not(:disabled){background:#f4f6f9;border-color:#c6ccd4}',
      '.blex-btn:focus-visible{outline:none;box-shadow:0 0 0 2px rgba(0,174,236,.35)}',
      '.blex-btn:disabled{opacity:.55;cursor:not-allowed}',
      '.blex-btn-soft{border-color:#b7e7fa;background:#f0faff;color:#007eb3}',
      '.blex-btn-soft:hover:not(:disabled){background:#e2f6ff;border-color:#00aeec}',
      '.blex-btn-ghost{border-color:transparent;background:transparent;color:#4e5359;padding:0 9px}',
      '.blex-btn-ghost:hover:not(:disabled){background:#ebedf0;color:#18191c}',
      '.blex-btn-primary{border-color:#00aeec;background:#00aeec;color:#fff;font-weight:600}',
      '.blex-btn-primary:hover:not(:disabled){background:#009cd6;border-color:#009cd6}',
      '.blex-btn-primary:disabled{background:#e3e5e7;border-color:#e3e5e7;color:#757b82;opacity:1}',

      '.blex-win-foot{display:flex;align-items:center;justify-content:space-between;gap:12px;height:48px;padding:0 16px;background:#f6f7f9;border-top:1px solid #e7e9ec;flex-shrink:0}',
      '.blex-status{font-size:12px;color:#4e5359;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}',
      '.blex-status[data-tone="ok"]{color:#0e7a43}',
      '.blex-status[data-tone="warn"]{color:#a15c00}',
      '.blex-status[data-tone="err"]{color:#c92a37}',
      '.blex-foot-actions{display:flex;align-items:center;gap:8px;flex-shrink:0}',
      '.blex-dirty-hint{font-size:12px;color:#61666d;white-space:nowrap}',
      '.blex-dirty-hint.is-dirty{color:#a15c00;font-weight:600}',

      // 窄视口响应：侧栏自动折叠为顶部水平导航
      '@media (max-width:620px){',
      '.blex-win-main{grid-template-columns:1fr;grid-template-rows:auto minmax(0,1fr)}',
      '.blex-nav{flex-direction:row;padding:8px 10px;border-right:0;border-bottom:1px solid #e7e9ec;overflow-x:auto}',
      '.blex-nav-list{flex-direction:row;width:max-content;min-width:100%}',
      '.blex-nav-btn{justify-content:center;flex:0 0 auto;width:auto;padding:0 10px;height:32px;font-size:12px}',
      '.blex-nav-btn svg{display:none}',
      '.blex-room-pill,.blex-dirty-hint{display:none}',
      '}',

      '@media (prefers-reduced-motion:reduce){',
      '.blex-fab-dock,.blex-fab,.blex-fab-inner,.blex-fab-tip,.blex-win,.blex-switch-track,.blex-switch-track::after,.blex-card-chevron{transition:none!important}',
      '.blex-spin{animation:none!important}',
      '}'
    ].join('\n');
  }

  function applyHideKeywords() {
    const on = runtime.config.hideKeywordEnabled;
    const doc = chatDoc();
    const rootEl = doc.documentElement;
    if (rootEl) rootEl.classList.toggle('blex-hide-on', !!on);
    document.documentElement.classList.toggle('blex-hide-on', !!on);
    let style = doc.getElementById('blex-hide-style') || document.getElementById('blex-hide-style');
    if (!on) { if (style) style.remove(); return; }
    if (!style) {
      style = doc.createElement('style');
      style.id = 'blex-hide-style';
      (doc.head || document.head).appendChild(style);
    }
    style.textContent = 'html.blex-hide-on #chat-items .chat-item.danmaku-item[data-blex-hide="1"]{display:none!important}';
    scanHide();
  }

  function scanHide() {
    if (!runtime.config.hideKeywordEnabled) return;
    const words = parseLines(runtime.config.hideKeywordText);
    chatQueryAll('#chat-items .chat-item.danmaku-item').forEach((item) => {
      if (!words.length) { delete item.dataset.blexHide; return; }
      const text = normalizeText(item.dataset.danmaku || '');
      if (words.some((w) => text.includes(w))) item.dataset.blexHide = '1';
      else delete item.dataset.blexHide;
    });
  }

  function refreshActionButtons() {
    const on = runtime.config.copyButtonsEnabled || runtime.config.plusOneButtonsEnabled;
    const doc = chatDoc();
    doc.querySelectorAll('.blex-actions').forEach((el) => el.remove());
    if (doc !== document) document.querySelectorAll('.blex-actions').forEach((el) => el.remove());
    if (!on) return;
    chatQueryAll('#chat-items .chat-item.danmaku-item').forEach(attachItemActions);
  }

  function attachItemActions(item) {
    if (!runtime.config.copyButtonsEnabled && !runtime.config.plusOneButtonsEnabled) return;
    const text = normalizeText(item.getAttribute('data-danmaku') || '');
    if (!text || item.querySelector('.blex-actions')) return;

    const showCopy = runtime.config.copyButtonsEnabled && !isEmoticonRow(item);
    const showPlus = runtime.config.plusOneButtonsEnabled;
    if (!showCopy && !showPlus) return;

    const doc = item.ownerDocument || document;
    const wrap = doc.createElement('span');
    wrap.className = 'blex-actions';

    if (showCopy) {
      const copy = doc.createElement('button');
      copy.type = 'button';
      copy.className = 'blex-action';
      copy.textContent = '复制';
      copy.addEventListener('click', async (event) => {
        event.preventDefault();
        event.stopPropagation();
        const ok = await copyText(text);
        setStatus(ok ? '已复制到剪贴板' : '复制失败');
      });
      wrap.appendChild(copy);
    }

    if (showPlus) {
      const plus = doc.createElement('button');
      plus.type = 'button';
      plus.className = 'blex-action';
      plus.textContent = '+1';
      plus.addEventListener('click', (event) => {
        event.preventDefault();
        event.stopPropagation();
        const payload = readRowPayload(item);
        if (!payload) return;
        const replyExtra = payload.replyMid
          ? { replyMid: payload.replyMid, replyAttr: payload.replyAttr || 0, replyUname: payload.replyUname || '' }
          : null;
        if (payload.emoticon) {
          queueDanmaku(payload.text, 'plus one emoticon', Object.assign({
            emoticon: true,
            fileId: payload.fileId,
            emoticonUnique: payload.emoticonUnique,
            image: payload.image
          }, replyExtra || {}));
        } else {
          queueDanmaku(payload.text, 'plus one', replyExtra);
        }
      });
      wrap.appendChild(plus);
    }

    item.appendChild(wrap);
  }

  function watchChat() {
    if (runtime.chatObserver) return;
    const attach = () => {
      const doc = chatDoc();
      const root = doc.querySelector('#chat-items');
      if (!root) { setTimeout(attach, 1500); return; }
      const ViewMO = (doc.defaultView && doc.defaultView.MutationObserver) || MutationObserver;
      runtime.chatObserver = new ViewMO((mutations) => {
        let touched = false;
        mutations.forEach((mutation) => {
          mutation.addedNodes.forEach((node) => {
            if (!(node instanceof Element)) return;
            const dmItems = [];
            if (node.classList.contains('chat-item') && node.classList.contains('danmaku-item')) {
              dmItems.push(node);
            }
            node.querySelectorAll('.chat-item.danmaku-item').forEach((el) => {
              dmItems.push(el);
            });
            dmItems.forEach((el) => {
              attachItemActions(el);
              touched = true;
            });
          });
        });
        if (touched && runtime.config.hideKeywordEnabled) scanHide();
      });
      runtime.chatObserver.observe(root, { childList: true, subtree: true });
      root.querySelectorAll('.chat-item.danmaku-item').forEach((el) => {
        attachItemActions(el);
      });
      scanHide();
    };
    attach();
  }

  // ---------------------------------------------------------------- 播放器内弹幕悬停菜单（复用原生 mouseEnter / mouseLeave）
  // 直接调用 B 站 danmaku-x 原生模型的 mouseEnter() / mouseLeave()：
  // 暂停时给原节点挂 .bili-danmaku-x-paused，并对该条实例临时禁回收（不改原型、不克隆、不藏原节点）；
  // 移开或右键时恢复原动画，引擎自动按原速度续播并补齐 endTime/middle，天然支持多次悬停。
  function playerDoc() {
    const frames = Array.from(document.querySelectorAll('iframe'));
    for (let i = 0; i < frames.length; i += 1) {
      try {
        const doc = frames[i].contentDocument;
        if (doc && doc.querySelector('.danmaku-item-container, .web-player-danmaku')) return doc;
      } catch (error) { /* 跳跨域 */ }
    }
    return document;
  }

  function getDanmakuEngine(doc) {
    try {
      const view = doc && doc.defaultView;
      if (view && view.__blexDanmakuEngine && view.__blexDanmakuEngine.danmaku) return view.__blexDanmakuEngine;
    } catch (error) { /* ignore */ }
    if (runtime.danmakuEngine && runtime.danmakuEngine.danmaku) return runtime.danmakuEngine;
    const pWin = playerWindow();
    if (pWin && pWin.__blexDanmakuEngine && pWin.__blexDanmakuEngine.danmaku) return pWin.__blexDanmakuEngine;
    return null;
  }

  function getVisualDanmakuItems(engine) {
    const dm = engine && engine.danmaku;
    if (!dm) return [];
    const cores = [dm.magic && dm.magic.core, dm.core, dm.live && dm.live.core];
    const out = [];
    const seen = new Set();
    for (let i = 0; i < cores.length; i += 1) {
      const va = cores[i] && cores[i].manager && cores[i].manager.visualArray;
      if (!Array.isArray(va)) continue;
      for (let j = 0; j < va.length; j += 1) {
        const item = va[j];
        if (item && item.element && item.showed && typeof item.mouseEnter === 'function' && !seen.has(item)) {
          seen.add(item);
          out.push(item);
        }
      }
    }
    return out;
  }

  function installPlayerDanmakuMenu() {
    if (runtime.playerMenuInstalled) return;
    runtime.playerMenuInstalled = true;

    let tries = 0;
    const boot = () => {
      const doc = playerDoc();
      if (!doc.querySelector('.danmaku-item-container, .web-player-danmaku')) {
        if (tries++ < 120) setTimeout(boot, 500);
        return;
      }
      runtime.playerDoc = doc;
      // 播放器 iframe 一到，房间号就确定得下来了（blanc/<roomid>），补一次解析与发送拦截
      try { resolveIdentity({ isNavigation: false }); } catch (error) { /* ignore */ }
      try { tryHookChildFrameSends(); } catch (error) { /* ignore */ }
      try { scanChatInputEnhancers(); } catch (error) { /* ignore */ }
      watchWebModeExit();
      tryPatchDanmakuEngine();
      injectMenuStyle(doc);
      bindDanmakuHover(doc);
    };
    boot();
  }

  function injectMenuStyle(doc) {
    if (doc.getElementById('blex-dm-menu-style')) return;
    const style = doc.createElement('style');
    style.id = 'blex-dm-menu-style';
    style.textContent = [
      '#blex-dm-menu{position:fixed;z-index:2147483600;display:flex;gap:4px;padding:4px;border-radius:6px;background:rgba(24,26,28,.94);box-shadow:0 4px 14px rgba(0,0,0,.4);font:12px/1.4 -apple-system,sans-serif;pointer-events:auto}',
      '#blex-dm-menu button{height:24px;padding:0 10px;border:1px solid rgba(255,255,255,.22);border-radius:4px;background:rgba(255,255,255,.08);color:#fff;font-size:12px;cursor:pointer;line-height:1}',
      '#blex-dm-menu button:hover{background:#00aeec;border-color:#00aeec}'
    ].join('');
    doc.head.appendChild(style);
  }

  function isEmojiOnly(el) {
    if (!el) return false;
    if (normalizeText(el.getAttribute('data-danmaku') || el.textContent || '')) return false;
    return !!el.querySelector('img');
  }

  function resolveItemReplyMeta(td, text, emoticonUnique) {
    const directMid = String(
      (td && (td.reply_mid || td.replyMid || (td.reply && td.reply.reply_mid) || (td.extra && td.extra.reply_mid))) || ''
    ).trim();
    if (directMid && directMid !== '0') {
      return {
        replyMid: directMid,
        replyAttr: Number((td && (td.reply_attr || (td.reply && td.reply.reply_is_mystery ? 1 : 0))) || 0),
        replyUname: String((td && (td.reply_uname || (td.reply && td.reply.reply_uname))) || '')
      };
    }
    const idStr = String((td && (td.id_str || td.dmid || td.idStr)) || '').trim();
    return lookupDanmakuReplyMeta(idStr, text, emoticonUnique);
  }

  function danmakuPayloadFromItem(item) {
    const el = item && item.element;
    const td = (item && item.textData) || {};
    const img = el && el.querySelector ? el.querySelector('img') : null;
    const imgSrc = (item && item.resource && item.resource.url) ||
      (td.emoticonOptions && td.emoticonOptions.url) ||
      (img ? (img.getAttribute('src') || img.src || '') : '');
    const isEmote = td.dmType === 1 ||
      td.mode === 2014 ||
      !!(td.emoticonOptions && (td.emoticonOptions.emoticon_unique || td.emoticonOptions.url)) ||
      isEmojiOnly(el);

    if (isEmote) {
      const unique = (td.emoticonOptions && td.emoticonOptions.emoticon_unique) ||
        td.emoticon_unique ||
        emoteUniqueByUrl(imgSrc) || '';
      const label = normalizeText(td.text || (el && el.getAttribute('data-danmaku')) || '') || '表情';
      const reply = resolveItemReplyMeta(td, label, unique);
      return {
        text: label,
        emoticon: true,
        emoticonUnique: unique,
        image: imgSrc,
        label: label,
        replyMid: reply ? reply.replyMid : '',
        replyAttr: reply ? reply.replyAttr : 0,
        replyUname: reply ? reply.replyUname : '',
        el: el
      };
    }

    const text = normalizeText(td.text || (el && (el.getAttribute('data-danmaku') || el.textContent)) || '');
    const reply = resolveItemReplyMeta(td, text, '');
    return {
      text: text,
      emoticon: false,
      replyMid: reply ? reply.replyMid : '',
      replyAttr: reply ? reply.replyAttr : 0,
      replyUname: reply ? reply.replyUname : '',
      el: el
    };
  }

  function hidePlayerMenu() {
    if (dmState.menu && dmState.menu.parentNode) dmState.menu.parentNode.removeChild(dmState.menu);
    dmState.menu = null;
  }

  function pauseDanmakuItem(item) {
    if (!item || !item.element || !item.element.isConnected) return false;
    if (typeof item.mouseEnter !== 'function' || typeof item.mouseLeave !== 'function') return false;
    if (item.__blexPaused) return true;
    item.__blexPaused = true;
    item.shouldDestroy = () => false;
    item.mouseEnter();
    item.element.style.outline = '1px solid rgba(0,174,236,.85)';
    item.element.style.borderRadius = '3px';
    return true;
  }

  function resumeDanmakuItem(item) {
    if (!item || !item.__blexPaused) return;
    delete item.__blexPaused;
    try { item.mouseLeave(); } catch (error) { /* ignore */ }
    delete item.shouldDestroy;
    if (item.element) {
      item.element.style.outline = '';
      item.element.style.borderRadius = '';
    }
  }

  function clearHover() {
    dmState.suppressUntil = Date.now() + HOVER_SUPPRESS_MS;
    dmState.armItem = null;
    clearTimeout(dmState.armTimer);
    dmState.armTimer = 0;
    try { if (dmState.prime) dmState.prime(); } catch (error) { /* ignore */ }
    const item = dmState.item;
    dmState.item = null;
    hidePlayerMenu();
    if (item) resumeDanmakuItem(item);
  }

  function topBridge() {
    try {
      const top = window.top;
      if (top && top !== window && top.__BLEX__) return top.__BLEX__;
    } catch (error) { /* 跨域 */ }
    try {
      const pWin = getPageWindow();
      const pTop = pWin && pWin.top;
      if (pTop && pTop !== pWin && pTop.__BLEX_BRIDGE__) return pTop.__BLEX_BRIDGE__;
    } catch (error) { /* 跨域 */ }
    return null;
  }

  function dmCopy(text) {
    const b = topBridge();
    if (b && b.copyText) return b.copyText(text);
    return copyText(text);
  }

  function dmQueue(text, replyExtra) {
    const b = topBridge();
    if (b && b.queueDanmaku) { b.queueDanmaku(text, 'player danmaku plus one', replyExtra || null); return; }
    queueDanmaku(text, 'player danmaku plus one', replyExtra || null);
  }

  function dmQueueEmote(unique, image, label, replyExtra) {
    const b = topBridge();
    const display = normalizeText(label || '') || '表情';
    const extra = Object.assign({ emoticon: true, fileId: unique, emoticonUnique: unique, image: image || '' }, replyExtra || {});
    if (b && b.queueDanmaku) { b.queueDanmaku(display, 'player danmaku plus one', extra); return; }
    queueDanmaku(display, 'player danmaku plus one', extra);
  }

  function dmStatus(text) {
    const b = topBridge();
    if (b && b.setStatus) b.setStatus(text);
    else setStatus(text);
  }

  function elFrameRect(doc) {
    try {
      const list = Array.prototype.slice.call(document.querySelectorAll('iframe'));
      for (let i = 0; i < list.length; i += 1) {
        let same = false;
        try { same = list[i].contentDocument === doc; } catch (error) { same = false; }
        if (!same) continue;
        const r = list[i].getBoundingClientRect();
        return { x: r.left + (list[i].clientLeft || 0), y: r.top + (list[i].clientTop || 0) };
      }
    } catch (error) { /* ignore */ }
    return { x: 0, y: 0 };
  }

  function offsetRect(r, off) {
    return { left: r.left + off.x, right: r.right + off.x, top: r.top + off.y, bottom: r.bottom + off.y };
  }

  function isVisibleDanmaku(el) {
    try {
      if (!el || !el.isConnected || !el.classList.contains('bili-danmaku-x-show')) return false;
      const r = el.getBoundingClientRect();
      if (r.width < 2 || r.height < 2) return false;
      const view = (el.ownerDocument && el.ownerDocument.defaultView) || window;
      const cs = view.getComputedStyle(el);
      if (!cs || cs.display === 'none' || cs.visibility === 'hidden') return false;
      if (Number(cs.getPropertyValue('--opacity')) === 0 || Number(cs.opacity) === 0) return false;
      return true;
    } catch (error) { return false; }
  }

  function nearArm(el, doc, x, y, extraX) {
    try {
      if (!isVisibleDanmaku(el)) return false;
      const off = elFrameRect(doc);
      const lx = x - off.x;
      const ly = y - off.y;
      const r = el.getBoundingClientRect();
      const ex = Number(extraX) || 0;
      return lx >= r.left - ex && lx <= r.right + ex && ly >= r.top - 10 && ly <= r.bottom + 10;
    } catch (error) { return false; }
  }

  // 直接按引擎 visualArray 中原生节点的实时屏幕矩形命中，不依赖 pointer-events 注入，兼容纯表情与半出屏弹幕
  function hitDanmakuItemAt(doc, topX, topY) {
    const engine = getDanmakuEngine(doc);
    if (!engine) return null;
    const items = getVisualDanmakuItems(engine);
    if (!items.length) return null;

    const off = elFrameRect(doc);
    const x = topX - off.x;
    const y = topY - off.y;
    const vw = doc.documentElement.clientWidth || 1320;
    const edgeBand = 28;
    let best = null;
    let bestDist = Infinity;

    for (let i = items.length - 1; i >= 0; i -= 1) {
      const item = items[i];
      const el = item.element;
      if (!isVisibleDanmaku(el)) continue;
      const r = el.getBoundingClientRect();
      if (y < r.top || y > r.bottom) continue;
      const inXDirect = x >= Math.max(r.left, 0) && x <= Math.min(r.right, vw);
      const inXEdge = r.left < 0 && x <= edgeBand && r.right > 0;
      if (!inXDirect && !inXEdge) continue;
      const dx = inXDirect ? 0 : Math.abs(Math.min(Math.max(r.left, 0), vw) - x);
      const dy = Math.abs((r.top + r.bottom) / 2 - y);
      const dist = dy + dx * 3;
      if (dist < bestDist) { bestDist = dist; best = item; }
    }
    return best;
  }

  // 指针是否仍在「暂停中的原生弹幕 + 菜单」联合区域内
  function hoverAlive(doc) {
    const item = dmState.item;
    if (!doc || !item || !isVisibleDanmaku(item.element)) return false;
    const off = elFrameRect(doc);
    const rects = [offsetRect(item.element.getBoundingClientRect(), off)];
    if (dmState.menu && dmState.menu.isConnected) {
      rects.push(offsetRect(dmState.menu.getBoundingClientRect(), off));
    }
    let l = Infinity; let t = Infinity; let r = -Infinity; let b = -Infinity;
    rects.forEach((q) => {
      l = Math.min(l, q.left); t = Math.min(t, q.top);
      r = Math.max(r, q.right); b = Math.max(b, q.bottom);
    });
    const pad = 16;
    return dmState.px >= l - pad && dmState.px <= r + pad && dmState.py >= t - pad && dmState.py <= b + pad;
  }

  function bindDanmakuHover(doc) {
    if (!doc || doc.__blexHover) return;
    doc.__blexHover = true;
    dmState.doc = doc;
    dmState.px = -1;
    dmState.py = -1;

    function doFreeze(item) {
      dmState.armTimer = 0;
      if (!item || dmState.item) return;
      if (!isVisibleDanmaku(item.element)) return;
      if (hitDanmakuItemAt(doc, dmState.px, dmState.py) !== item && !nearArm(item.element, doc, dmState.px, dmState.py, 46)) {
        return;
      }
      if (!pauseDanmakuItem(item)) return;
      dmState.item = item;
      showPlayerMenu(doc, item);
    }

    function onPointer(x, y) {
      dmState.px = x;
      dmState.py = y;
      if (!runtime.config.playerDanmakuMenuEnabled) {
        if (dmState.item) clearHover();
        return;
      }
      if (dmState.item) {
        if (!hoverAlive(doc)) clearHover();
        return;
      }
      if (Date.now() < (dmState.suppressUntil || 0)) return;
      const hit = hitDanmakuItemAt(doc, x, y);
      if (!hit) {
        if (dmState.armItem && nearArm(dmState.armItem.element, doc, x, y, 46)) return;
        dmState.armItem = null;
        clearTimeout(dmState.armTimer);
        dmState.armTimer = 0;
        return;
      }
      if (dmState.armItem && dmState.armItem !== hit && nearArm(dmState.armItem.element, doc, x, y, 46)) return;
      if (hit !== dmState.armItem) {
        dmState.armItem = hit;
        clearTimeout(dmState.armTimer);
        dmState.armTimer = setTimeout(() => doFreeze(hit), HOVER_DWELL_MS);
      }
    }

    dmState.prime = function primeAfterSuppress() {
      clearTimeout(dmState.primeTimer);
      const delay = Math.max(0, (dmState.suppressUntil || 0) - Date.now()) + 30;
      dmState.primeTimer = setTimeout(() => {
        if (dmState.item || dmState.px < 0 || dmState.py < 0) return;
        onPointer(dmState.px, dmState.py);
      }, delay);
    };

    const onDocMove = (event) => {
      const off = elFrameRect(doc);
      onPointer(event.clientX + off.x, event.clientY + off.y);
    };
    const leaveNow = () => { if (dmState.item) clearHover(); };

    doc.addEventListener('mousemove', onDocMove, true);
    doc.addEventListener('mouseleave', (event) => {
      if (event.target === doc.documentElement || event.target === doc.body) leaveNow();
    }, true);
    doc.addEventListener('mouseout', (event) => { if (!event.relatedTarget) leaveNow(); }, true);
    doc.addEventListener('contextmenu', leaveNow, true);

    const topWin = (() => { try { return window.top; } catch (error) { return null; } })();
    const topDoc = topWin && topWin !== window ? (() => { try { return topWin.document; } catch (error) { return null; } })() : null;
    if (topDoc) {
      topDoc.addEventListener('mousemove', (event) => onPointer(event.clientX, event.clientY), true);
      topDoc.addEventListener('mouseleave', (event) => {
        if (event.target === topDoc.documentElement || event.target === topDoc.body) leaveNow();
      }, true);
      topDoc.addEventListener('mouseout', (event) => { if (!event.relatedTarget) leaveNow(); }, true);
    }
    if (topWin) {
      topWin.addEventListener('blur', leaveNow);
      if (topDoc) {
        topDoc.addEventListener('visibilitychange', () => {
          if (topDoc.visibilityState !== 'visible') leaveNow();
        });
      }
    }
  }

  function showPlayerMenu(doc, item) {
    hidePlayerMenu();
    const el = item && item.element;
    if (!el || !el.isConnected) return;
    const payload = danmakuPayloadFromItem(item);
    if (!payload.text && !payload.emoticon) return;

    const menu = doc.createElement('div');
    menu.id = 'blex-dm-menu';
    const onlyPlus = !!payload.emoticon;
    menu.innerHTML = onlyPlus
      ? '<button type="button" data-act="plus1">+1</button>'
      : '<button type="button" data-act="copy">复制</button><button type="button" data-act="plus1">+1</button>';
    menu.dataset.blexKind = onlyPlus ? 'emoji' : 'text';
    doc.body.appendChild(menu);

    const rect = el.getBoundingClientRect();
    const vw = doc.documentElement.clientWidth || (doc.defaultView && doc.defaultView.innerWidth) || 800;
    const vh = doc.documentElement.clientHeight || (doc.defaultView && doc.defaultView.innerHeight) || 600;
    const mw = menu.offsetWidth || 60;
    const mh = menu.offsetHeight || 34;
    const GAP = 8;
    const cx = (rect.left + rect.right) / 2;
    const left = Math.max(4, Math.min(cx - mw / 2, vw - mw - 4));
    const above = rect.top - mh - GAP;
    const below = rect.bottom + GAP;
    let top;
    if (above >= 4) top = above;
    else if (below + mh <= vh - 4) top = below;
    else top = Math.max(4, Math.min(above, vh - mh - 4));
    menu.style.left = Math.round(left) + 'px';
    menu.style.top = Math.round(top) + 'px';

    menu.addEventListener('mousedown', (event) => { event.stopPropagation(); event.preventDefault(); });
    menu.addEventListener('click', (event) => {
      const btn = event.target.closest('[data-act]');
      if (!btn) return;
      event.preventDefault();
      event.stopPropagation();
      if (btn.dataset.act === 'copy') {
        dmCopy(payload.text).then((ok) => {
          dmStatus(ok ? '已复制：' + payload.text : '复制失败');
        });
      } else {
        const replyExtra = payload.replyMid
          ? { replyMid: payload.replyMid, replyAttr: payload.replyAttr || 0, replyUname: payload.replyUname || '' }
          : null;
        const replyPrefix = payload.replyUname ? ('@' + payload.replyUname + ' ') : '';
        if (payload.emoticon) {
          if (!payload.emoticonUnique) {
            dmStatus('这个表情不在当前房间表情库里，发不了');
            return;
          }
          dmQueueEmote(payload.emoticonUnique, payload.image, payload.label, replyExtra);
          dmStatus('已 +1：' + replyPrefix + (payload.label || '表情'));
        } else {
          dmQueue(payload.text, replyExtra);
          dmStatus('已 +1：' + replyPrefix + payload.text);
        }
      }
    });

    dmState.menu = menu;
  }

  function isTopFrame() {
    try { return window.self === window.top; } catch (error) { return false; }
  }

  function installKeyboard() {
    document.addEventListener('keydown', (event) => {
      if (event.key === 'Escape' && !event.altKey && !event.ctrlKey && !event.metaKey && !event.shiftKey) {
        if (closeScPopover()) {
          event.preventDefault();
          event.stopPropagation();
          return;
        }
        const b = !isTopFrame() ? topBridge() : null;
        if (b && b.closeScPopover && b.closeScPopover()) {
          event.preventDefault();
          event.stopPropagation();
          return;
        }
        if (closeMemePicker()) {
          event.preventDefault();
          event.stopPropagation();
          return;
        }
        if (b && b.closeMemePicker && b.closeMemePicker()) {
          event.preventDefault();
          event.stopPropagation();
          return;
        }
        if (isPanelOpen()) {
          event.preventDefault();
          event.stopPropagation();
          closePanel();
        } else if (b && b.closePanelIfOpen && b.closePanelIfOpen()) {
          event.preventDefault();
          event.stopPropagation();
        }
        return;
      }
    });
  }

  function injectStyle() {
    // 面板与悬浮球样式已全部隔离在 Shadow DOM 内；此处仅保留宿主页面与 blanc iframe 内元素样式
    const css = [
      '#blex-panel-root,#blex-toast-host,#blex-meme-picker-host,#blex-sc-popover-host{visibility:visible!important}',
      '.blex-row-failed .danmaku-item-right{text-decoration:line-through;color:#9aa0a6}',
      '.blex-own-tag{margin-left:2px;color:#d93025;font-size:12px}',
      '#blex-dm-menu{position:fixed;z-index:2147483600;display:flex;gap:4px;padding:4px;border-radius:6px;background:rgba(24,26,28,.94);box-shadow:0 4px 14px rgba(0,0,0,.4)}',
      '#blex-dm-menu button{height:24px;padding:0 10px;border:1px solid rgba(255,255,255,.22);border-radius:4px;background:rgba(255,255,255,.08);color:#fff;font-size:12px;cursor:pointer}',
      '#blex-dm-menu button:hover{background:#00aeec;border-color:#00aeec}',
      '.blex-actions{display:inline-flex;gap:4px;margin-left:6px;vertical-align:middle}',
      '.blex-action{min-width:30px;height:18px;padding:0 5px;border:1px solid rgba(0,174,236,.45);border-radius:4px;background:rgba(0,174,236,.08);color:#0075a8;font-size:12px;line-height:16px;cursor:pointer}',
      '.blex-action:hover{background:rgba(0,174,236,.16);border-color:#00aeec}',
      '#sidebar-vm .side-bar-cntr.blex-has-dock{height:auto!important;min-height:120px}',
      '#sidebar-vm .blex-sidebar-btn{display:flex;align-items:center;justify-content:center;width:44px;height:56px;margin:4px 0;padding:4px 0;box-sizing:border-box;position:relative;border-radius:8px;color:#16a34a;cursor:pointer;user-select:none;transition:background-color .15s ease,color .15s ease}',
      '#sidebar-vm .blex-sidebar-btn:hover{background:rgba(22,163,74,.1);color:#15803d}',
      '#sidebar-vm .blex-sidebar-btn.is-open{background:rgba(22,163,74,.15);color:#15803d;box-shadow:inset 0 0 0 1px rgba(22,163,74,.32)}',
      '#sidebar-vm .blex-sidebar-btn-cntr{display:flex;flex-direction:column;align-items:center;justify-content:center;width:100%}',
      '#sidebar-vm .blex-sidebar-icon{width:24px;height:24px;display:inline-flex;align-items:center;justify-content:center}',
      '#sidebar-vm .blex-sidebar-icon svg{width:22px;height:22px;display:block}',
      '#sidebar-vm .blex-sidebar-text{margin:3px 0 0;padding:0;font-size:12px;line-height:16px;font-weight:500;color:currentColor;white-space:nowrap}'
    ].join('\n');
    if (typeof GM_addStyle === 'function') GM_addStyle(css);
    else { const style = document.createElement('style'); style.textContent = css; document.head.appendChild(style); }
  }

  // ---------------------------------------------------------------- 配置 / 工具
  function readStorageRaw(key) {
    try {
      const raw = typeof GM_getValue === 'function' ? GM_getValue(key, '') : localStorage.getItem(key);
      return raw == null ? '' : String(raw);
    } catch (error) {
      logError('readStorage ' + key, error);
      return '';
    }
  }

  function writeStorageRaw(key, value) {
    try {
      const str = value == null ? '' : String(value);
      if (typeof GM_setValue === 'function') GM_setValue(key, str);
      else localStorage.setItem(key, str);
    } catch (error) {
      logError('writeStorage ' + key, error);
    }
  }

  function loadConfig() {
    try {
      const raw = readStorageRaw(CONFIG_KEY);
      const parsed = raw ? JSON.parse(raw) : {};
      return normalizeConfig({ ...defaultConfig, ...parsed });
    } catch (error) { return { ...defaultConfig }; }
  }

  function saveConfig(config) {
    try {
      writeStorageRaw(CONFIG_KEY, JSON.stringify(config));
    } catch (error) { logError('saveConfig', error); }
  }

  function normalizeConfig(config) {
    const next = { ...defaultConfig, ...config };
    next.autoWebFullscreen = !!next.autoWebFullscreen;
    next.autoHighestQuality = next.autoHighestQuality !== false;
    next.playerDanmakuMenuEnabled = next.playerDanmakuMenuEnabled !== false;
    next.plusOneButtonsEnabled = next.plusOneButtonsEnabled !== false;
    next.copyButtonsEnabled = next.copyButtonsEnabled !== false;
    next.sendConfirmEnabled = next.sendConfirmEnabled !== false;
    next.longDanmakuSplitEnabled = next.longDanmakuSplitEnabled !== false;
    next.blockOfficialChatToast = next.blockOfficialChatToast !== false;
    next.hideKeywordEnabled = !!next.hideKeywordEnabled;
    next.hideKeywordText = String(next.hideKeywordText == null ? '' : next.hideKeywordText);
    next.showPanelButton = next.showPanelButton !== false;
    const splitSec = Number(next.splitSendIntervalSeconds);
    next.splitSendIntervalSeconds = Number.isFinite(splitSec) && splitSec > 0
      ? Number(clamp(splitSec, 0.8, 10).toFixed(1))
      : DEFAULT_SPLIT_INTERVAL_SEC;
    const toastOp = Number(next.toastOpacity);
    next.toastOpacity = Number.isFinite(toastOp) ? clamp(Math.round(toastOp), 10, 100) : DEFAULT_TOAST_OPACITY;
    const toastSec = Number(next.sendFailToastSeconds);
    next.sendFailToastSeconds = Number.isFinite(toastSec) && toastSec > 0 ? clamp(Math.round(toastSec), 1, 300) : DEFAULT_SEND_FAIL_TOAST_SECONDS;
    const emoteToastSec = Number(next.emoteFailToastSeconds);
    next.emoteFailToastSeconds = Number.isFinite(emoteToastSec) && emoteToastSec > 0 ? clamp(Math.round(emoteToastSec), 1, 300) : DEFAULT_EMOTE_FAIL_TOAST_SECONDS;
    const logMax = Number(next.sendLogMaxItems);
    next.sendLogMaxItems = Number.isFinite(logMax) && logMax > 0 ? clamp(Math.round(logMax), MIN_SEND_LOG_LIMIT, MAX_SEND_LOG_LIMIT) : DEFAULT_SEND_LOG_LIMIT;
    const scMax = Number(next.scLogMaxItems);
    next.scLogMaxItems = Number.isFinite(scMax) && scMax > 0 ? clamp(Math.round(scMax), MIN_SC_LOG_LIMIT, MAX_SC_LOG_LIMIT) : DEFAULT_SC_LOG_LIMIT;
    next.fabSide = next.fabSide === 'left' ? 'left' : 'right';
    const fy = Number(next.fabYRatio);
    next.fabYRatio = Number.isFinite(fy) ? clamp(fy, 0, 1) : 0.78;
    const px = next.panelXRatio === null || next.panelXRatio === undefined || next.panelXRatio === '' ? null : Number(next.panelXRatio);
    const py = next.panelYRatio === null || next.panelYRatio === undefined || next.panelYRatio === '' ? null : Number(next.panelYRatio);
    next.panelXRatio = px !== null && Number.isFinite(px) ? clamp(px, 0, 1) : null;
    next.panelYRatio = py !== null && Number.isFinite(py) ? clamp(py, 0, 1) : null;
    next.activeTab = ['play', 'danmaku', 'mod', 'logs', 'sc'].includes(next.activeTab) ? next.activeTab : 'play';
    return next;
  }

  function parseLines(text) { return String(text || '').split(/\r?\n/).map(normalizeText).filter(Boolean); }
  function normalizeText(text) { return String(text || '').replace(/\s+/g, ' ').trim(); }
  function clamp(v, min, max) { const n = Number(v); if (!Number.isFinite(n)) return min; return Math.min(max, Math.max(min, n)); }
  function sleep(ms) { return new Promise((resolve) => setTimeout(resolve, ms)); }

  function getCookie(name) {
    const m = document.cookie.match(new RegExp('(?:^|; )' + name.replace(/[.*+?^${}()|[\]\\]/g, '\\$&') + '=([^;]*)'));
    return m ? decodeURIComponent(m[1]) : '';
  }

  function requestUrl(input) {
    if (typeof input === 'string') return input;
    if (input && typeof input.url === 'string') return input.url;
    return '';
  }

  function escapeHtml(v) {
    return String(v == null ? '' : v).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
  }

  function getPageWindow() {
    try { return typeof unsafeWindow !== 'undefined' ? unsafeWindow : window; } catch (error) { return window; }
  }

  function log(...args) { console.info('[' + SCRIPT_NAME + ']', ...args); }
  function logError(context, error) { console.error('[' + SCRIPT_NAME + '] ' + context, error); }
})();
