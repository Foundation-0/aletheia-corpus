# RECEIPT: SAFE_TO_REBOOT=TRUE (iGPU pin not boot-tested; wonkiness cause not established)
`hyprctl configerrors`: 0 (empty). eDP-1 and DP-3 healthy at 0x0 / 0x1080, scale 2.

## Modified (backups in ./backups/)
- `~/.config/systemd/user/aletheion-therm-display-guard.service`: now starts with the graphical session.
  before `16017b03561d9451b1c4c752357d13df91dd1929aacb5ea89be6be733fd9231f`
  after  `f19b808285170619ab9cae56f23a6f1760cd92d01bb82f43e4e809208c75027c`
- `~/.config/hypr/aletheia-zenbook-duo.conf`: removed; unused and conflicting.
  before `30dbb37fc4abf9719808ebbc966e3940b27ba50f9b8199e8b9b333052cbd7d8c`

## Audited, unchanged (SHA-256; paths under ~/.config unless shown)
907eddc68deabc3ecb5c3337bf76ebb90a7603052e203ac35e50235348a5b65d hypr/autostart.lua
6ee81c66c5ae850b30a29061bc93c8b5f752a028d6f2b3e29cd07b3ee6be3d34 hypr/bindings.lua
1707878aa2480d0c13b9570f793eeb3254115c5e32249666a6a0a9e6b1424c61 hypr/hyprland.lua
3db582d18fda68af5e271b85e05618d55cf65faa24cece40884be213e36da034 hypr/input.lua
546c14a7afa42688ff38679cdbb8acdc7b500ea159a98c6d05140be3010824a5 hypr/looknfeel.lua
7f2d2de93e8f9377159b7a4fedf1f923107098103ccda1bdb13358d004345394 hypr/monitors.lua
2fded88a27b89f33cbc2b64a1258117df74b591f39a84c78ec3504a7d3b09136 hypr/xdph.conf
8674c758b41d2308fd194e08b81957e89ce16ba1839087b9ce4eda5149026e3c hypr/hyprsunset.conf
aaa6fcb604d770653bee1ff874927e9ae91248d39160d86a9258f80b8acccd57 uwsm/env.d/20-ux582hs-igpu.conf
db1bc67010a5a66580b0ea687e169ee0d110b3cd4aec65def5c70b222ef8d2b4 omarchy/shell.json
e8b0dc8393c13918df9233fc13eb4da253909c0753025261f9a8c13d0fb27b45 systemd/user/screenpad-button.service
d631647b93813ad2d38e3ccb9e6738072934cca815762d41aadc425737eb68f0 systemd/user/aletheia-stay-awake.service
4df6f7725f52bbe7dc00ad57fe16257c2544233f3c8fb8d30462868dbe6341a0 systemd/user/aletheia-toroid-watchdog.service
76b7ab324153649b173642f5239aa3b068fee61fb5767de84687b7e99c09d523 systemd/user/aletheia-toroid-watchdog.timer
58ff5e634db36e5d494627de1def9e83a2705cc9766ffca2766556d4cd3b343e systemd/user/wayland-wm@hyprland.desktop.service.d/60-interactive-priority.conf
29e787e130bc47212819e607307ada1bcb4c30220cfd430a24dd0079503133fe ~/.local/bin/aletheion-display
95928fc4c0a7ac1edd386e55959a917d7d6ebb83aac365882dc2a43027e24872 ~/.local/bin/aletheion-brightness-sync
bf42047234ca2fb9060bdcbcd8e78742cb0f318a8a29d1b45fd27dd47bfb61c9 ~/.local/bin/aletheion-therm-display-guard
56c1baab06fdd741a2269155830782fe836a0c422fd1ece722adedd58acc4c55 ~/.local/bin/screenpad-button

## Before reboot
Raise brightness. If shutdown hangs, hold power. Black screen: Ctrl+Alt+F3, then
`mv ~/.config/uwsm/env.d/20-ux582hs-igpu.conf{,.disabled} && reboot`
