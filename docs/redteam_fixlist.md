# HQC-DFR 論文：該修正的問題清單（給外部覆核用）

針對 `paper/main.tex`（標題 *Beyond Global Syndrome-Weight Variance…*, 2026-12-07 版）。
每一項附上：**問題 → 證據 → 建議怎麼改**。分三級：A=可能被退稿的硬傷，B=嚴謹性漏洞，C=措辭。

所有數值都在本機重跑驗證過（MPFR 4.2.2，分支 `exp/worst-message-model2`）。

---

## A 級：硬傷

### A1. 認證的量不是 FO 證明需要的量
- **問題**：摘要與 §1 說 DFR 界撐起 FO IND-CCA2。但 HHK17 的 δ-correctness 是對訊息取**最大**：`δ = E_key[ max_m Pr[fail | key, m] ]`。論文 §5 / Table 6 認證的是**均勻訊息平均**的 Model 2 界，不是 δ。
- **證據（本機重跑）**：把 Lemma 5.1 平手係數從 127 改成 254（= 對任意固定訊息成立的 worst-case 版本，數學上正當：固定碼字 c 時 block 失敗需要某個其他 dRM 碼字落在距離 ≤ wt(e) 內，故 `f_c(e) ≤ |S|+|T|`，生成函數係數全非負所以對每個 m 都成立），重新認證得到：
  - HQC-1：2⁻¹²²·¹⁶⁶⁷（目標 2⁻¹²⁷ → **超標 +6.19 bits**）
  - HQC-3：2⁻¹⁹⁰·⁶¹²⁶（目標 2⁻¹⁹² → **超標 +6.08 bits**）
  - HQC-5：2⁻²⁴⁷·⁹¹⁰³（目標 2⁻²⁵⁶ → **超標 +9.66 bits**）
  - 均勻模式仍完全重現論文的 −128.36 / −196.70 / −257.57（連 hex 都一樣），確認改動沒破壞原路徑。
- **為什麼是硬傷**：HQC-1 均勻界距目標只有 1.36 bits 餘裕，比論文自己報告的訊息偏差（Table 7 的 +2.9～+4.8 bits proxy）小。Kirtchakov 在固定訊息下對 F 的下界 2⁻¹²⁶·³⁹ 已高過 2⁻¹²⁷。論文把這解釋成「平均 vs 偏差，不是矛盾」(§1 Related Work 末段)，等於迴避 FO 真正關心的 max。
- **建議**：
  1. 不要再暗示均勻界能支撐 FO。明確寫出均勻 vs worst-message 的區別。
  2. 補上 worst-message 認證結果（上面三個數），即使超標也要寫——這本身是誠實且更重要的結果。
  3. 更準的做法：用 §4 的 per-byte 平手係數 a(c)=2·(c&0x7F)（均勻平均剛好 =127），對具體合法碼字 m_0 / m_opt / m_sa 算 per-codeword 界，看**合法**訊息（非全 0x7F 理論值）會不會把 HQC-1 推過 2⁻¹²⁷。
     *（註：此步我判斷已越過「檢查論文」而進入「找攻擊用最壞訊息」，故未代跑，建議由作者自行決定是否執行。）*

### A2. 「pure-kernel Lean 4 Model 2 bounds」講過頭
- **問題**：標題／摘要給人「DFR 界有 Lean 形式化」的印象。實際上**撐起 DFR 結論的四個結果，沒有一個是完整形式化的**：
  - Thm 4.3（1-WHT 公式）：只證兩個零件（`odd_rep_walsh_nonzero`、`lt_xor_iff_bit_zero`），定理本身紙筆證明。§9 自己承認列為 future work。
  - Lemma 5.1（127/254）：Lean 把 `mdsInnerA` 直接**定義**成 `min(C(2d,j), raw)`，只證 `mdsInnerA_le_choose`（≤ C(2d,j)）。**沒證**「真實失敗質量 ≤ raw」這條關鍵不等式。
  - MDS union bound：`indicator_ge_le_choose` 只證 `1[r≤X] ≤ C(X,r)`，上面的期望／獨立性／MDS 均勻性步驟全是散文。
  - 認證數值（−128.36 等）：100% 由 `certify_mds_full_interval.c` + MPFR 產出，Lean 看不到任何浮點界。Lemma 5.2（truncated-ring）、Lemma 5.3（bivariate Chernoff）**完全沒有** Lean 內容。
- **建議**：標題／摘要把「Lean-verified Model 2 bounds」改成誠實說法，例如「Lean-verified algebraic lemmas supporting a C/MPFR interval certificate」。正文補一句：所有 DFR 數值為 C+MPFR，Lean 僅提供支撐代數。

### A3. §6 bridge 的「Lean 驗證」對 HQC 實例不成立
- **問題**：`vIntra_exact_affine_bridge` 是關於 Lean 函數 `vIntraExact` 的恆等式，而 `vIntraExact` 是**被定義**成 `γ0·B + B(B−1)γ0ex + 2βex·S_intra + R` 的。「`vIntraExact` 等於 HQC 真實超幾何 block variance」這件事是靠 C 腳本（`exp_step5…`、`exp_step4…`）斷言的，不在 Lean 裡。
- **建議**：§6 把「exact bridge verified in Lean」限定為「對所定義 functional 的代數恆等式」，HQC 實例化的對應由 C/GMP 驗證，兩者分開講。

---

## B 級：嚴謹性漏洞

### B1. 方向捨入可能沒真的生效
- **問題**：`certify_mds_full_interval.c` 用 `#pragma STDC FENV_ACCESS ON` + `-frounding-math`，但 clang 在 `-O3` 下對 FENV_ACCESS 的支援長期不完整，編譯器可能把運算順序重排、把 `fesetround` 的效果最佳化掉，使「outward rounding」失真。
- **建議**：用 `-ffp-model=strict` 重編交叉比對；或用 Arb / FLINT 的 ball arithmetic 獨立重算 HQC-1 的值。4 位小數吻合才站得住。

### B2. dRM 差分測試沒寫進論文
- **問題**：`exp_step4_official_ref_diff.c` 檔頭第 3 項說有拿官方 `reed_muller_decode` 對 5,000 個 block 做差分，但論文 §8 只報告 sampler 與 RS 的結果。平手規則是全文核心，這項**一定要**寫進去，並列出平手 block 數。
- **建議**：§8 補 dRM 差分結果；另外把完整 e2e witness 構造出 (u,v) 丟進官方 `hqc_pke_decrypt` 實跑一次（§8 註腳已承認這沒單獨記錄）。

### B3. 統計部分（§6–§7）
- **B3a 共線性**：Table 4 把 S_intra 與 V_intra 當「兩個預測變數」，但它們相關係數 0.9999，實質是同一個。應明說。
- **B3b 關聯斷層**：R²=0.774 是**單一 block** 失敗率；和安全性相關的是第 16 階尾端。單 block R² 與尾端的關係沒驗證，不能當成「解釋了 DFR」。
- **B3c OOS 不足**：只有 15 把 key，z∈[−2.3, 1.28]，**沒涵蓋**論文主張所在的高 z 尾端。c₁ 樣本內 0.073、OOS 0.094（差 28%），用「z=1.22，一致」帶過，檢定力很低。
- **B3d MCMC 無診斷**：沒有 R-hat、每鏈 ESS、自相關。Q₃ 比值從 0.51 跳到 1.83，雜訊大，卻從 k≤3 外推到 k=16。至少補收斂診斷與 per-chain ESS。
- **B3e MTV 比較疑似稻草人**：MTV 從未主張 V_MTV 能預測單 block 失敗率。拿 R²=0.0001 對比可能被讀為打稻草人。應改成中性陳述。

### B4. KeyGen 過濾對策不完整（§8 第 5 項）
- 截斷 key 分佈後 IND-CPA 歸約需重證——論文只說「remain important considerations」。
- 實際降多少 DFR 沒量化，只有 proxy。
- 沒跟更直接的做法（改對稱平手規則，§9 future work 已提）比較成本效益。

---

## C 級：措辭

### C1. §3 的 C1–C3 框架
- C1（逐點訊息無關）、C3（F⇒D）可能被讀成在反駁沒人主張過的東西——規格只用 D⇒F。witness 的 F∧¬D 機制（16 錯全落 parity、systematic 位元組沒動）對 systematic code 很直接。Thm 3.1 是教科書事實。
- 建議：改稱「kernel-verified test vectors」，降低這節篇幅與語氣，把機制直接講清楚，別包裝成「反駁三個假設」。

### C2. 摘要數字過載
- 摘要塞了 +2.93～+3.24 bits 等一堆數字，容易被讀成「DFR 增加了這麼多」（其實是 proxy）。建議移出摘要或加限定語。
- 全文到處 4 位小數、±誤差、hex float，容易被讀成精度表演。保留必要的，其餘移到附錄。

### C3. 「56 theorems」口徑
- 把 `pTilde_nonneg`、`pStar_le_one` 這種一行引理都算進去。建議保留總數但附拆解：撐 DFR 結論 = 0 完整（4 partial 零件）；witness = 17 完整（固定輸入上）；spectrum 代數 ≈ 20 完整（針對定義的 functional）；其餘為 Spec-6.1 重現與輔助引理。

---

## 本機已驗證的事實（供覆核者引用）
1. 均勻模式重現論文 −128.3600 / −196.6955 / −257.5679（含 hex），改動無副作用。
2. worst-message 模式（係數 254）：−122.1667 / −190.6126 / −247.9103，純 C fallback 與 MPFR 4 位小數一致。
3. RS 編碼器（Python 移植自 `Witness.lean` 的 `rsEncode`）通過 msg1 KAT 與 30-syndrome 檢查；m_opt / m_sa 的 τ 位元和 = 4634 / 4809，與論文 §7 一致。

*整理於 2026-12-08，分支 `exp/worst-message-model2`。詳細 Lean 對照見 `docs/lean_claim_map.md`。*
