#!/bin/sh
# 由 mj-ref-land.css 生成「仅手机横屏」版本（三人麻将 / mobile.html 用，它们的电脑版还没改）
cd "$(dirname "$0")/.." && sed 's/@media (orientation: landscape) {/@media (orientation: landscape) and (max-height: 560px) {/' mj-ref-land.css > mj-ref-land-phone.css
