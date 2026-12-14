import imbrie.QRL6F
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCRec
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertYC
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QPClsWinAsm
import imbrie.QRCI
import imbrie.QRL6

/-! # QRL6E · L6e: `HallPlyR 12960` at every `zs ⊇ zsStop` from L6a–d and `ClsBudgetsW` (M9 L6)

Round of 2026-12-09. New file; no existing file edited. Work order: `QRL6_workorder.md`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPBXT
  QPBXTC QPBXTCStop

namespace QRL6E

open PX.FH QPBXTC.CLEx QPBXTCCert QPBXTCCertYC QPBXTCCls QPClsWin QRCI QRL6

/-! ## 1. Pure arithmetic -/

/-- **Geometry of a row's interval** (pure): `a`, `b' = b - 1` within `H/4` of the endpoints `eL ≤ eR`
(`H = eR - eL`) give `a ≤ b'` and `2H + 4 ≤ 4 (b' + 1 - a) ≤ 6H + 4`. -/
theorem peGeom {eL eR a b' : ℤ} (_hLR : eL ≤ eR) (ha : 4 * |a - eL| ≤ eR - eL)
    (hb : 4 * |b' - eR| ≤ eR - eL) :
    a ≤ b' ∧ 2 * (eR - eL) + 4 ≤ 4 * (b' + 1 - a) ∧ 4 * (b' + 1 - a) ≤ 6 * (eR - eL) + 4 := by
  have h1 := abs_le.mp (show |a - eL| ≤ (eR - eL) / 4 + 1 by
    have := abs_nonneg (a - eL); omega)
  have h2 := abs_le.mp (show |b' - eR| ≤ (eR - eL) / 4 + 1 by
    have := abs_nonneg (b' - eR); omega)
  have h3 := le_abs_self (a - eL)
  have h4 := neg_abs_le (a - eL)
  have h5 := le_abs_self (b' - eR)
  have h6 := neg_abs_le (b' - eR)
  refine ⟨by omega, by omega, by omega⟩

/-- **Test points** (pure): `y ∈ [a, b']`, `a, b'` within `H/4` of the endpoints, spacing `w ≥ 1` with
`H < 16 w` and (`w = 1` or `w ≤ H`): some `y + j w`, `|j| ≤ 4`, lies in `[eL, eR]`. -/
theorem peGrid {eL eR a b' y w : ℤ} (_hLR : eL ≤ eR) (ha : 4 * |a - eL| ≤ eR - eL)
    (hb : 4 * |b' - eR| ≤ eR - eL) (hay : a ≤ y) (hyb : y ≤ b') (_hw : 1 ≤ w) (hH : eR - eL < 16 * w)
    (hwH : w = 1 ∨ w ≤ eR - eL) :
    ∃ j : ℤ, -4 ≤ j ∧ j ≤ 4 ∧ eL ≤ y + j * w ∧ y + j * w ≤ eR := by
  have h3 := le_abs_self (a - eL)
  have h4 := neg_abs_le (a - eL)
  have h5 := le_abs_self (b' - eR)
  have h6 := neg_abs_le (b' - eR)
  by_cases hl : y < eL
  · have hd : 4 * (eL - y) ≤ eR - eL := by omega
    have hw' : w ≤ eR - eL := by omega
    by_cases c1 : eL - y ≤ w
    · exact ⟨1, by omega, by omega, by omega, by omega⟩
    by_cases c2 : eL - y ≤ 2 * w
    · exact ⟨2, by omega, by omega, by omega, by omega⟩
    by_cases c3 : eL - y ≤ 3 * w
    · exact ⟨3, by omega, by omega, by omega, by omega⟩
    exact ⟨4, by omega, by omega, by omega, by omega⟩
  by_cases hr : eR < y
  · have hd : 4 * (y - eR) ≤ eR - eL := by omega
    have hw' : w ≤ eR - eL := by omega
    by_cases c1 : y - eR ≤ w
    · exact ⟨-1, by omega, by omega, by omega, by omega⟩
    by_cases c2 : y - eR ≤ 2 * w
    · exact ⟨-2, by omega, by omega, by omega, by omega⟩
    by_cases c3 : y - eR ≤ 3 * w
    · exact ⟨-3, by omega, by omega, by omega, by omega⟩
    exact ⟨-4, by omega, by omega, by omega, by omega⟩
  · exact ⟨0, by omega, by omega, by omega, by omega⟩

/-- The grid spacing of the length bin `k`. -/
def peW (k : ℕ) : ℤ := if 2 ≤ k then 2 ^ (k - 2) else 1

theorem peW_facts (k : ℕ) : 1 ≤ peW k ∧ 4 * (2 : ℤ) ^ k ≤ 16 * peW k ∧
    (peW k = 1 ∨ 16 * peW k ≤ 4 * (2 : ℤ) ^ k) := by
  unfold peW
  split_ifs with h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    simp only [Nat.add_sub_cancel, pow_add]
    refine ⟨one_le_pow₀ (by norm_num), by norm_num; nlinarith, Or.inr (by norm_num; nlinarith)⟩
  · refine ⟨le_rfl, ?_, Or.inl rfl⟩
    have : k ≤ 1 := by omega
    interval_cases k <;> norm_num

/-- **Row facts in a length bin** (pure): from `2^k ≤ len < 2^(k+1)` (`len = b' + 1 - a`) and the geometry,
`H < 4·2^k`, `4·2^k ≤ 6H + 4`. -/
theorem peBin {H len X : ℤ} (h1 : 2 * H + 4 ≤ 4 * len) (h2 : 4 * len ≤ 6 * H + 4) (hX1 : X ≤ len)
    (hX2 : len < 2 * X) : H < 4 * X ∧ 4 * X ≤ 6 * H + 4 := by
  constructor <;> omega

/-- **At most `27` clocks per bin** (pure): `aF` grows by `1.7` per step; rows of a bin of `Y = 4·2^k` have
`Y ≤ 6·10⁴ g + 4` and `g < 12 Y`. -/
theorem peSpread (a : ℕ → ℕ) (hr : ∀ k k', k < k' → 17 * a k ≤ 10 * a k') {Y t1 t2 g1 g2 : ℕ}
    (h1 : g1 < a (t1 + 1)) (hg1 : Y ≤ 60000 * g1 + 4) (h2 : a t2 ≤ g2) (hg2 : g2 < 12 * Y) :
    t2 ≤ t1 + 26 := by
  by_contra hlt
  push Not at hlt
  have chain : ∀ m : ℕ, 17 ^ m * a (t1 + 1) ≤ 10 ^ m * a (t1 + 1 + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have := hr (t1 + 1 + m) (t1 + 1 + (m + 1)) (by omega)
      calc 17 ^ (m + 1) * a (t1 + 1) = 17 * (17 ^ m * a (t1 + 1)) := by ring
        _ ≤ 17 * (10 ^ m * a (t1 + 1 + m)) := Nat.mul_le_mul_left _ ih
        _ = 10 ^ m * (17 * a (t1 + 1 + m)) := by ring
        _ ≤ 10 ^ m * (10 * a (t1 + 1 + (m + 1))) := Nat.mul_le_mul_left _ this
        _ = 10 ^ (m + 1) * a (t1 + 1 + (m + 1)) := by ring
  have c26 := chain 26
  have mono : a (t1 + 1 + 26) ≤ a t2 := by
    rcases Nat.eq_or_lt_of_le (show t1 + 1 + 26 ≤ t2 by omega) with h | h
    · rw [h]
    · have := hr (t1 + 1 + 26) t2 h
      omega
  have hY : Y < 60000 * a (t1 + 1) := by omega
  have hA : a t2 < 12 * Y := by omega
  have e1 : 17 ^ 26 * Y < 17 ^ 26 * (60000 * a (t1 + 1)) :=
    Nat.mul_lt_mul_of_pos_left hY (by positivity)
  have e2 : 10 ^ 26 * a (t1 + 1 + 26) ≤ 10 ^ 26 * a t2 := Nat.mul_le_mul_left _ mono
  have e3 : 10 ^ 26 * a t2 < 10 ^ 26 * (12 * Y) := Nat.mul_lt_mul_of_pos_left hA (by positivity)
  have e4 : 17 ^ 26 * (60000 * a (t1 + 1)) = 60000 * (17 ^ 26 * a (t1 + 1)) := by ring
  have e5 : 60000 * (17 ^ 26 * a (t1 + 1)) ≤ 60000 * (10 ^ 26 * a (t1 + 1 + 26)) :=
    Nat.mul_le_mul_left _ c26
  have e6 : 60000 * (10 ^ 26 * (12 * Y)) = (720000 * 10 ^ 26) * Y := by ring
  have : (720000 * 10 ^ 26) * Y < 17 ^ 26 * Y := by
    have hYpos : 0 < Y := by omega
    exact Nat.mul_lt_mul_of_pos_right (by norm_num) hYpos
  omega

/-! ## 1b. Small structural lemmas -/

/-- The representative of a set of sites: some element (`0` for the empty set). -/
def peRep (U : Set ℤ) : ℤ := if h : U.Nonempty then h.choose else 0

theorem peRep_mem {U : Set ℤ} (h : U.Nonempty) : peRep U ∈ U := by
  unfold peRep; simp only [h, ↓reduceDIte]; exact h.choose_spec

/-- A site lies in its own component. -/
theorem peReg_self (cs : List PX.FH.BirthRec) (KA : ℝ) (tg : PX.FH.BirthRec → ℕ) (x : ℤ) :
    x ∈ QPBXTCCls.Reg cs KA tg x := by
  unfold QPBXTCCls.Reg
  split_ifs with h
  · obtain ⟨b, hb, hg⟩ := h
    exact ⟨b, hb, b, hb, hg, Relation.EqvGen.refl _, hg⟩
  · rfl

theorem peEnds {r : KRow} (h : (act r).Nonempty) :
    endS r false = (act r).min' h ∧ endS r true = (act r).max' h ∧ endS r false ≤ endS r true ∧
      hullLen r = endS r true - endS r false := by
  simp only [endS, hullLen, h, ↓reduceDIte]
  refine ⟨by simp, by simp, ?_, by simp⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact Finset.min'_le_max' _ h

theorem peEnds_mem {r : KRow} (h : (act r).Nonempty) (s : Bool) : endS r s ∈ act r := by
  simp only [endS, h, ↓reduceDIte]
  split_ifs
  · exact Finset.max'_mem _ _
  · exact Finset.min'_mem _ _

/-- The root cell map is monotone below `L`. -/
theorem peRoot_mono {L : ℕ} (X : State L) {x x' : ℕ} (h : x ≤ x') (hL : x' < L) :
    QUY1Tree.rootCell X x ≤ QUY1Tree.rootCell X x' := by
  unfold QUY1Tree.rootCell
  simp only [hL, lt_of_le_of_lt h hL, ↓reduceDIte]
  exact I1RPCell.cellOf_mono X.part (Fin.mk_le_mk.mpr h)

theorem pePi_mono {L : ℕ} (X : State L) (O : Finset ℕ) {x x' : ℤ} (h : x ≤ x') (h0 : 0 ≤ x')
    (hL : x' < (L : ℤ)) :
    QRM7.piS (QUY1Tree.rootCell X) O x ≤ QRM7.piS (QUY1Tree.rootCell X) O x' := by
  unfold QRM7.piS
  refine QRM7.projC_mono O (peRoot_mono X (Int.toNat_le_toNat h) ?_)
  omega

/-- Counting kept rows through tagged rows. -/
theorem peKept_countP {L : ℕ} (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (τ : LEx L) (R : KRow → Bool) :
    (keptRowsOf plusAt val keep τ).countP R =
      (tagged plusAt val τ).countP (fun x => keep x.1 x.2 && R x.2) := by
  unfold keptRowsOf tagged
  rw [List.countP_flatMap, List.countP_flatMap]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp [List.countP_filter, List.countP_map, Function.comp_def, Bool.and_comm]

/-- Facts on the tagged rows of a term: window of the node, sites of `Λ`, clock. -/
theorem peTagF_facts {F : RuleFam} {γ : ℝ} {L : ℕ} (ω : Disorder) (τ : CLEx L)
    {x : SInfo L × KRow} (hx : x ∈ tagF (F := F) (γ := γ) ω τ) :
    x.2.I ∈ x.1.wins ∧ (∀ s ∈ act x.2, 0 ≤ s ∧ s < (L : ℤ)) ∧ x.2.t = x.1.clock := by
  have hmap : (tagPF F γ ω τ).map Prod.snd = tagF (F := F) (γ := γ) ω τ :=
    QRL6F.pfTagP_map_snd _ _ τ []
  rw [← hmap] at hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  obtain ⟨z, z', hk⟩ := QRL6F.pfTagP_krows _ _ τ [] e he
  obtain ⟨h1, h2⟩ := QRL6F.pfKrows_row hk
  exact ⟨h1, h2, QRL6F.pfTagP_clock _ _ τ [] e he⟩

/-- **Window-only projected hull**: the projected hull `[π x₁, π x₂]` of two sites of one window of the
node contains `u` (implies `ProjHull`, which also allows contact sites). -/
def ProjHullW {L : ℕ} (ρ : ℕ → ℕ) (O : Finset ℕ) (σ : SInfo L) (u : ℕ) : Prop :=
  ∃ I ∈ σ.wins, ∃ x₁ x₂ : ℤ, InIv I x₁ ∧ InIv I x₂ ∧ QRM7.piS ρ O x₁ ≤ u ∧ u ≤ QRM7.piS ρ O x₂

/-- **The geometry of one kept row in a length bin** (pure given the row data): from `a ≤ y < b' + 1`,
`a`, `b'` within `H/4` of the endpoints, and `⌊log₂ (b' + 1 - a)⌋ = k`: the grade is in the dyadic range of
`4·2^k` and some test point `y + j·w`, `|j| ≤ 4`, has the row's window-only projected hull around its image. -/
theorem peRowGeo {L : ℕ} (X : State L) (O : Finset ℕ) (σ : SInfo L) (r : KRow) (g : ℕ)
    (hI : r.I ∈ σ.wins) (hL : ∀ s ∈ act r, 0 ≤ s ∧ s < (L : ℤ)) (hact : (act r).Nonempty)
    (hg12 : (g : ℝ) ≤ 12 * (hullLen r : ℝ)) (hg4 : (hullLen r : ℝ) ≤ 10000 * g) {a b' y : ℤ}
    (ha : 4 * |a - endS r false| ≤ hullLen r) (hb : 4 * |b' - endS r true| ≤ hullLen r) (k : ℕ)
    (hay : a ≤ y) (hyb : y < b' + 1) (hk : Nat.log 2 (b' + 1 - a).toNat = k) :
    (4 * 2 ^ k ≤ 60000 * g + 4 ∧ g < 12 * (4 * 2 ^ k)) ∧
      ∃ j : ℤ, -4 ≤ j ∧ j ≤ 4 ∧
        ProjHullW (QUY1Tree.rootCell X) O σ (QRM7.piS (QUY1Tree.rootCell X) O (y + j * peW k)) := by
  obtain ⟨e1, e2, e3, e4⟩ := peEnds hact
  have ha' : 4 * |a - endS r false| ≤ endS r true - endS r false := by rw [← e4]; exact ha
  have hb' : 4 * |b' - endS r true| ≤ endS r true - endS r false := by rw [← e4]; exact hb
  obtain ⟨g1, g2, g3⟩ := peGeom e3 ha' hb'
  have hn : 1 ≤ (b' + 1 - a).toNat := by omega
  have hpow1 : 2 ^ k ≤ (b' + 1 - a).toNat := by
    rw [← hk]; exact Nat.pow_log_le_self 2 (by omega)
  have hpow2 : (b' + 1 - a).toNat < 2 ^ (k + 1) := by
    rw [← hk]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hX1 : (2 : ℤ) ^ k ≤ b' + 1 - a := by
    have : ((2 ^ k : ℕ) : ℤ) ≤ ((b' + 1 - a).toNat : ℤ) := by exact_mod_cast hpow1
    rw [Int.toNat_of_nonneg (by omega)] at this
    exact_mod_cast this
  have hX2 : b' + 1 - a < 2 * (2 : ℤ) ^ k := by
    have : (((b' + 1 - a).toNat : ℕ) : ℤ) < ((2 ^ (k + 1) : ℕ) : ℤ) := by exact_mod_cast hpow2
    rw [Int.toNat_of_nonneg (by omega)] at this
    push_cast at this
    rw [pow_succ] at this
    linarith
  obtain ⟨b1, b2⟩ := peBin g2 g3 hX1 hX2
  have hg12' : (g : ℤ) ≤ 12 * hullLen r := by exact_mod_cast hg12
  have hg4' : hullLen r ≤ 10000 * (g : ℤ) := by exact_mod_cast hg4
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have : (4 : ℤ) * 2 ^ k ≤ 60000 * g + 4 := by omega
    exact_mod_cast this
  · have : (g : ℤ) < 12 * (4 * 2 ^ k) := by omega
    exact_mod_cast this
  · obtain ⟨w1, w2, w3⟩ := peW_facts k
    obtain ⟨j, hj1, hj2, hj3, hj4⟩ := peGrid (eL := endS r false) (eR := endS r true) (a := a) (b' := b')
      (y := y) (w := peW k) e3 ha' hb' hay (by omega) w1 (by omega) (by
        rcases w3 with h | h
        · exact Or.inl h
        · exact Or.inr (by omega))
    refine ⟨j, hj1, hj2, r.I, hI, endS r false, endS r true, ?_, ?_, ?_, ?_⟩
    · exact (Finset.mem_filter.mp (peEnds_mem hact false)).2
    · exact (Finset.mem_filter.mp (peEnds_mem hact true)).2
    · have h0 := (hL _ (peEnds_mem hact false)).1
      have h1 := (hL _ (peEnds_mem hact true))
      exact pePi_mono X O hj3 (by omega) (by omega)
    · have h1 := (hL _ (peEnds_mem hact true))
      have h0 := (hL _ (peEnds_mem hact false)).1
      exact pePi_mono X O hj4 h1.1 h1.2

/-! ## 2. The window-only clock ply and the data of a kept row -/

section Rows
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem projHull_of_W {L : ℕ} {ρ : ℕ → ℕ} {O : Finset ℕ} {σ : SInfo L} {u : ℕ}
    (h : ProjHullW ρ O σ u) : ProjHull ρ O σ u := by
  obtain ⟨I, hI, x₁, x₂, h1, h2, h3, h4⟩ := h
  exact ⟨x₁, x₂, ⟨I, hI, h1⟩, ⟨I, hI, h2⟩, h3, h4⟩

/-- **`ClockPlyW Z`**: per projected point and clock, at most `6` tagged rows of non-root nodes that are not
`Z` and whose window-only projected hull contains the point. (`ClockPlyR` at `Z = zsQ` implies it.) -/
def ClockPlyW (P : DisorderLaw) (γ : ℝ) (Z : ZsO (F3q Crec P) γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (F3q Crec P) γ ω L j).ord.idx)
    (t : ShellIx (St (F3q Crec P) γ ω L j).aIdx), CapFail (F3q Crec P) γ L ω j i t →
      ∀ τ ∈ ltYCx (F3q Crec P) γ (cutQ Crec P γ) L ω j i t, lEvalC τ ≠ 0 → ∀ (u c : ℕ),
        (Finset.univ.filter fun v : Fin (tagF (F := F3q Crec P) (γ := γ) ω τ).length =>
          rootInfo τ ≠ some ((tagF (F := F3q Crec P) (γ := γ) ω τ).get v).1 ∧
          ¬ Z L ω j i t τ ((tagF (F := F3q Crec P) (γ := γ) ω τ).get v).1 ∧
          ((tagF (F := F3q Crec P) (γ := γ) ω τ).get v).2.t = c ∧
          ProjHullW (QUY1Tree.rootCell (St (F3q Crec P) γ ω L j)) (QRM7.repF (F3q Crec P) γ L ω j i)
            ((tagF (F := F3q Crec P) (γ := γ) ω τ).get v).1 u).card ≤ 6

theorem clockPlyW_of_R {P : DisorderLaw} {γ : ℝ}
    (h : ClockPlyR (F3q Crec P) γ (cutQ Crec P γ) (2 / 3)) : ClockPlyW (Crec := Crec) P γ (zsQ Crec P γ) := by
  intro L ω j i t hf τ hτ hne u c
  refine le_trans (Finset.card_le_card fun v hv => ?_) (h L ω j i t hf τ hτ hne u c)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact ⟨hv.1, hv.2.1, hv.2.2.1, projHull_of_W hv.2.2.2⟩

/-- **The data of a kept row** (L6a, L6b and the budgets): a node whose rows `selY` keeps is not the root, is
not in `zs`, has the bracket of its clock, a nonempty active set, `g ≤ 12 H`, `H ≤ 10⁴ g`, and its endpoint
components lie within `H/4` of the endpoints. -/
theorem peKept {P : DisorderLaw} {γ : ℝ} {KA p' : ℝ} (hγ : (F3q Crec P).InRange γ)
    {zs ps : ZsO (F3q Crec P) γ}
    (hA : RowClockWinR (F3q Crec P) γ (cutQ Crec P γ) (QPBXY.kTg Crec) (prPaper KA p') zs ps 10000)
    (hB : MovedLenR (F3q Crec P) γ (cutQ Crec P γ) (QPBXY.kTg Crec) (prPaper KA p') zs ps)
    (hBud : ClsBudgetsW (F3q Crec P) γ (cutQ Crec P γ) (QPBXY.kTg Crec) (prPaper KA p') zs ps)
    {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St (F3q Crec P) γ ω L j).ord.idx}
    {t : ShellIx (St (F3q Crec P) γ ω L j).aIdx} (hf : CapFail (F3q Crec P) γ L ω j i t)
    {τ : CLEx L} (hτ : τ ∈ ltYCx (F3q Crec P) γ (cutQ Crec P γ) L ω j i t) (hne : lEvalC τ ≠ 0)
    {x : SInfo L × KRow} (hx : x ∈ tagF (F := F3q Crec P) (γ := γ) ω τ)
    (hsel : selY (F3q Crec P) γ (QPBXY.kTg Crec) (clsW (F3q Crec P) γ (prPaper KA p') zs ps)
      L ω j i t τ x.1 = true) :
    rootInfo τ ≠ some x.1 ∧ ¬ zs L ω j i t τ x.1 ∧
      ((F3q Crec P).P γ).a (x.2.t + 1) ≤ x.1.grade ∧ x.1.grade < ((F3q Crec P).P γ).a (x.2.t + 2) ∧
      (act x.2).Nonempty ∧ (x.1.grade : ℝ) ≤ 12 * (hullLen x.2 : ℝ) ∧
      (hullLen x.2 : ℝ) ≤ 10000 * x.1.grade ∧
      ∀ (s : Bool) (y : ℤ), y ∈ Reg (csW (F3q Crec P) γ ω j i τ) (prPaper KA p').KA
        (tgF (F3q Crec P) γ) (endS x.2 s) → 4 * |y - endS x.2 s| ≤ hullLen x.2 := by
  obtain ⟨hO, hZ, hP, hT, hS, hSh⟩ := clsBudgets_of_W hBud
  have he := (selY_keep_iff (F3q Crec P) γ (cutQ Crec P γ) (QPBXY.kTg Crec) _ hO hZ hP hT hS hSh hf hτ
    hne x.1).mp hsel
  have hg := QPClsWin.gradePosR_F3g (Crec := Crec) P QUConst.qStar hγ (cutQ Crec P γ) L ω j i t hf τ hτ
    hne x hx
  obtain ⟨-, hn⟩ := effF_clsW_none hg he
  have hn' := hn
  change clsNW _ _ _ _ _ _ _ _ _ = none at hn'
  obtain ⟨hroot, -, hzs, -, -, -⟩ := clsNW_none_iff.mp hn'
  have h6a := hA L ω j i t hf τ hτ hne x hx hroot
  obtain ⟨b1, b2, b3⟩ := h6a
  obtain ⟨b4, b5, b6⟩ := b3 he
  exact ⟨hroot, hzs, b1, b2, b4, b5, b6, fun s y hy => hB L ω j i t hf τ hτ hne x hx he s y hy⟩

/-! ## 3. The cover of the rows of a bin through a point -/

/-- The left end `a` of the interval of a row: the representative of its left endpoint component. -/
def peA (cs : List PX.FH.BirthRec) (KA : ℝ) (tg : PX.FH.BirthRec → ℕ) (r : KRow) : ℤ :=
  peRep (QPBXTCCls.Reg cs KA tg (endS r false))

/-- The right end `b = rep U_R + 1` of the interval of a row. -/
def peB (cs : List PX.FH.BirthRec) (KA : ℝ) (tg : PX.FH.BirthRec → ℕ) (r : KRow) : ℤ :=
  peRep (QPBXTCCls.Reg cs KA tg (endS r true)) + 1

/-- The row's interval lies in the length bin `k` and contains `y`. -/
def peQ (cs : List PX.FH.BirthRec) (KA : ℝ) (tg : PX.FH.BirthRec → ℕ) (k : ℕ) (y : ℤ) (r : KRow) : Prop :=
  Nat.log 2 (peB cs KA tg r - peA cs KA tg r).toNat = k ∧ peA cs KA tg r ≤ y ∧ y < peB cs KA tg r

theorem peCover {P : DisorderLaw} {γ : ℝ} {KA p' : ℝ} (Z : ZsO (F3q Crec P) γ)
    (hCl : ClockPlyW (Crec := Crec) P γ Z) (hγ : (F3q Crec P).InRange γ)
    {zs ps : ZsO (F3q Crec P) γ}
    (hA : RowClockWinR (F3q Crec P) γ (cutQ Crec P γ) (QPBXY.kTg Crec) (prPaper KA p') zs ps 10000)
    (hB : MovedLenR (F3q Crec P) γ (cutQ Crec P γ) (QPBXY.kTg Crec) (prPaper KA p') zs ps)
    (hz : QRM7.ZsLe Z zs)
    (hBud : ClsBudgetsW (F3q Crec P) γ (cutQ Crec P γ) (QPBXY.kTg Crec) (prPaper KA p') zs ps)
    {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St (F3q Crec P) γ ω L j).ord.idx}
    {t : ShellIx (St (F3q Crec P) γ ω L j).aIdx} (hf : CapFail (F3q Crec P) γ L ω j i t)
    {τ : CLEx L} (hτ : τ ∈ ltYCx (F3q Crec P) γ (cutQ Crec P γ) L ω j i t) (hne : lEvalC τ ≠ 0)
    (k : ℕ) (y : ℤ) :
    (Finset.univ.filter fun v : Fin (tagF (F := F3q Crec P) (γ := γ) ω τ).length =>
      selY (F3q Crec P) γ (QPBXY.kTg Crec) (clsW (F3q Crec P) γ (prPaper KA p') zs ps) L ω j i t τ
        ((tagF (F := F3q Crec P) (γ := γ) ω τ).get v).1 = true ∧
      peQ (csW (F3q Crec P) γ ω j i τ) KA (tgF (F3q Crec P) γ) k y
        ((tagF (F := F3q Crec P) (γ := γ) ω τ).get v).2).card ≤ 1458 := by
  set tl := tagF (F := F3q Crec P) (γ := γ) ω τ with htl
  set S := Finset.univ.filter fun v : Fin tl.length =>
    selY (F3q Crec P) γ (QPBXY.kTg Crec) (clsW (F3q Crec P) γ (prPaper KA p') zs ps) L ω j i t τ
        (tl.get v).1 = true ∧ peQ (csW (F3q Crec P) γ ω j i τ) KA (tgF (F3q Crec P) γ) k y (tl.get v).2
    with hS
  have key : ∀ v ∈ S, ∃ jj : ℤ, -4 ≤ jj ∧ jj ≤ 4 ∧
      (rootInfo τ ≠ some (tl.get v).1 ∧ ¬ Z L ω j i t τ (tl.get v).1 ∧
        ProjHullW (QUY1Tree.rootCell (St (F3q Crec P) γ ω L j)) (QRM7.repF (F3q Crec P) γ L ω j i)
          (tl.get v).1
          (QRM7.piS (QUY1Tree.rootCell (St (F3q Crec P) γ ω L j)) (QRM7.repF (F3q Crec P) γ L ω j i)
            (y + jj * peW k))) ∧
      (4 * 2 ^ k ≤ 60000 * (tl.get v).1.grade + 4 ∧ (tl.get v).1.grade < 12 * (4 * 2 ^ k)) ∧
      QPPiv9b.aF P QUConst.qStar (tl.get v).2.t ≤ (tl.get v).1.grade ∧
      (tl.get v).1.grade < QPPiv9b.aF P QUConst.qStar ((tl.get v).2.t + 1) := by
    intro v hv
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hsel, hq1, hq2, hq3⟩ := hv
    have hx : tl.get v ∈ tl := List.get_mem _ _
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := peKept hγ hA hB hBud hf hτ hne hx hsel
    obtain ⟨f1, f2, f3⟩ := peTagF_facts ω τ hx
    have hamem : peA (csW (F3q Crec P) γ ω j i τ) KA (tgF (F3q Crec P) γ) (tl.get v).2 ∈
        QPBXTCCls.Reg (csW (F3q Crec P) γ ω j i τ) KA (tgF (F3q Crec P) γ)
          (endS (tl.get v).2 false) :=
      peRep_mem ⟨_, peReg_self _ _ _ _⟩
    have hbmem : peB (csW (F3q Crec P) γ ω j i τ) KA (tgF (F3q Crec P) γ) (tl.get v).2 - 1 ∈
        QPBXTCCls.Reg (csW (F3q Crec P) γ ω j i τ) KA (tgF (F3q Crec P) γ)
          (endS (tl.get v).2 true) := by
      have := peRep_mem (U := QPBXTCCls.Reg (csW (F3q Crec P) γ ω j i τ) KA
        (tgF (F3q Crec P) γ) (endS (tl.get v).2 true)) ⟨_, peReg_self _ _ _ _⟩
      simpa [peB] using this
    have hG := peRowGeo (St (F3q Crec P) γ ω L j)
      (QRM7.repF (F3q Crec P) γ L ω j i) (tl.get v).1 (tl.get v).2 (tl.get v).1.grade f1 f2 d5 d6 d7
      (a := peA (csW (F3q Crec P) γ ω j i τ) KA (tgF (F3q Crec P) γ) (tl.get v).2)
      (b' := peB (csW (F3q Crec P) γ ω j i τ) KA (tgF (F3q Crec P) γ) (tl.get v).2 - 1) (y := y)
      (d8 false _ hamem) (d8 true _ hbmem) k hq2 (by omega) (by rw [sub_add_cancel]; exact hq1)
    obtain ⟨⟨g1, g2⟩, jj, hj1, hj2, hph⟩ := hG
    exact ⟨jj, hj1, hj2, ⟨d1, fun h => d2 (hz _ _ _ _ _ _ _ h), hph⟩, ⟨g1, g2⟩, d3, d4⟩
  have hratio : ∀ k k', k < k' → 17 * QPPiv9b.aF P QUConst.qStar k ≤
      10 * QPPiv9b.aF P QUConst.qStar k' := fun k k' h => QPPiv9b.aF_ratio k' k h
  by_cases hS0 : S.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS0]; simp
  obtain ⟨v0, hv0, hmin⟩ := Finset.exists_min_image S (fun v => (tl.get v).2.t) hS0
  have hspread : ∀ v ∈ S, (tl.get v).2.t ≤ (tl.get v0).2.t + 26 := by
    intro v hv
    obtain ⟨_, _, _, _, ⟨_, h2⟩, b1, _⟩ := key v hv
    obtain ⟨_, _, _, _, ⟨h1', _⟩, _, b2'⟩ := key v0 hv0
    exact peSpread (QPPiv9b.aF P QUConst.qStar) hratio b2' h1' b1 h2
  have hsub : S ⊆ (Finset.Icc (tl.get v0).2.t ((tl.get v0).2.t + 26)).biUnion fun c =>
      (Finset.Icc (-4 : ℤ) 4).biUnion fun jj =>
        Finset.univ.filter fun v : Fin tl.length =>
          rootInfo τ ≠ some (tl.get v).1 ∧ ¬ Z L ω j i t τ (tl.get v).1 ∧ (tl.get v).2.t = c ∧
          ProjHullW (QUY1Tree.rootCell (St (F3q Crec P) γ ω L j)) (QRM7.repF (F3q Crec P) γ L ω j i)
            (tl.get v).1
            (QRM7.piS (QUY1Tree.rootCell (St (F3q Crec P) γ ω L j)) (QRM7.repF (F3q Crec P) γ L ω j i)
              (y + jj * peW k)) := by
    intro v hv
    obtain ⟨jj, h1, h2, ⟨r1, r2, r3⟩, _⟩ := key v hv
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(tl.get v).2.t, ⟨hmin v hv, hspread v hv⟩, jj, ⟨h1, h2⟩, r1, r2, rfl, r3⟩
  refine le_trans (Finset.card_le_card hsub) ?_
  refine le_trans (Finset.card_biUnion_le_card_mul _ _ 54 fun c _ => ?_) ?_
  · refine le_trans (Finset.card_biUnion_le_card_mul _ _ 6 fun jj _ => ?_) ?_
    · exact hCl L ω j i t hf τ hτ hne _ c
    · simp
  · simp only [Nat.card_Icc]
    omega

/-! ## 4. `HallPlyR 12960`, generic in the oracle `Z` -/

/-- **L6e, generic in the oracle `Z`**: from the window-only clock ply at `Z` (non-root rows that are not
`Z`), L6a, L6b, and the class budgets at any `zs ⊇ Z` and any `ps`, the record has length-bin ply `12960`
(in fact `1458`). -/
theorem l6e_of {P : DisorderLaw} {γ : ℝ} {KA p' : ℝ} (Z : ZsO (F3q Crec P) γ)
    (hCl : ClockPlyW (Crec := Crec) P γ Z) (hγ : (F3q Crec P).InRange γ)
    {zs ps : ZsO (F3q Crec P) γ}
    (hA : RowClockWinR (F3q Crec P) γ (cutQ Crec P γ) (QPBXY.kTg Crec) (prPaper KA p') zs ps 10000)
    (hB : MovedLenR (F3q Crec P) γ (cutQ Crec P γ) (QPBXY.kTg Crec) (prPaper KA p') zs ps)
    (hz : QRM7.ZsLe Z zs)
    (hBud : ClsBudgetsW (F3q Crec P) γ (cutQ Crec P γ) (QPBXY.kTg Crec) (prPaper KA p') zs ps) :
    HallPlyR (F3q Crec P) γ (cutQ Crec P γ) (QPBXY.kTg Crec) (prPaper KA p') zs ps 12960 := by
  intro L ω j i t hf τ hτ hne
  have hrow : ∀ r ∈ (recY (F3q Crec P) γ (QPBXY.kTg Crec) (clsW (F3q Crec P) γ (prPaper KA p') zs ps)
      L ω j i t τ).rows, ∃ x ∈ tagF (F := F3q Crec P) (γ := γ) ω τ, x.2 = r ∧
        selY (F3q Crec P) γ (QPBXY.kTg Crec) (clsW (F3q Crec P) γ (prPaper KA p') zs ps) L ω j i t τ
          x.1 = true := fun r hr => rec_row_tagged hτ hr
  refine ⟨peRep, ?_, ?_⟩
  · intro v
    obtain ⟨x, hx, hxr, hsel⟩ := hrow _ (List.get_mem _ v)
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := peKept hγ hA hB hBud hf hτ hne hx hsel
    rw [← hxr]
    have hamem : peA (csW (F3q Crec P) γ ω j i τ) KA (tgF (F3q Crec P) γ) x.2 ∈
        QPBXTCCls.Reg (csW (F3q Crec P) γ ω j i τ) KA (tgF (F3q Crec P) γ) (endS x.2 false) :=
      peRep_mem ⟨_, peReg_self _ _ _ _⟩
    have hbmem : peB (csW (F3q Crec P) γ ω j i τ) KA (tgF (F3q Crec P) γ) x.2 - 1 ∈
        QPBXTCCls.Reg (csW (F3q Crec P) γ ω j i τ) KA (tgF (F3q Crec P) γ) (endS x.2 true) := by
      have := peRep_mem (U := QPBXTCCls.Reg (csW (F3q Crec P) γ ω j i τ) KA
        (tgF (F3q Crec P) γ) (endS x.2 true)) ⟨_, peReg_self _ _ _ _⟩
      simpa [peB] using this
    obtain ⟨e1, e2, e3, e4⟩ := peEnds d5
    have ha' := d8 false _ hamem
    have hb' := d8 true _ hbmem
    rw [e4] at ha' hb'
    have := (peGeom e3 ha' hb').1
    show peA (csW (F3q Crec P) γ ω j i τ) KA (tgF (F3q Crec P) γ) x.2 <
      peB (csW (F3q Crec P) γ ω j i τ) KA (tgF (F3q Crec P) γ) x.2
    omega
  · intro k y
    have hperm : (recY (F3q Crec P) γ (QPBXY.kTg Crec) (clsW (F3q Crec P) γ (prPaper KA p') zs ps)
        L ω j i t τ).rows.Perm
        (keptRowsOf (plusRun (F3q Crec P) γ ω L) (QPT2RL.actRow (F3q Crec P) γ L ω)
          (fun σ _ => selY (F3q Crec P) γ (QPBXY.kTg Crec) (clsW (F3q Crec P) γ (prPaper KA p') zs ps)
            L ω j i t τ σ) (toL τ)) :=
      hRecRowsCC (F3q Crec P) γ L ω j i t (cutQ Crec P γ L ω j i t) _
        (QPBXY.pivOf (F3q Crec P) γ L ω j i fun _ => true) τ hτ
    have hfin : (Finset.univ.filter fun v : Fin (recY (F3q Crec P) γ (QPBXY.kTg Crec)
        (clsW (F3q Crec P) γ (prPaper KA p') zs ps) L ω j i t τ).rows.length =>
          peQ (csW (F3q Crec P) γ ω j i τ) KA (tgF (F3q Crec P) γ) k y
            ((recY (F3q Crec P) γ (QPBXY.kTg Crec) (clsW (F3q Crec P) γ (prPaper KA p') zs ps)
              L ω j i t τ).rows.get v)).card ≤ 12960 := by
      rw [QRL6F.pfCard_fin _ (peQ (csW (F3q Crec P) γ ω j i τ) KA (tgF (F3q Crec P) γ) k y),
        hperm.countP_eq, peKept_countP]
      have h2 := peCover Z hCl hγ hA hB hz hBud hf hτ hne k y
      refine le_trans (le_of_eq ?_) (h2.trans (by norm_num))
      have h3 := QRL6F.pfCard_fin (tagF (F := F3q Crec P) (γ := γ) ω τ) (fun x =>
        selY (F3q Crec P) γ (QPBXY.kTg Crec) (clsW (F3q Crec P) γ (prPaper KA p') zs ps) L ω j i t τ
          x.1 = true ∧ peQ (csW (F3q Crec P) γ ω j i τ) KA (tgF (F3q Crec P) γ) k y x.2)
      refine Eq.trans ?_ (Eq.trans h3.symm ?_)
      · refine List.countP_congr fun x _ => ?_
        simp
      · congr
    refine le_trans (le_of_eq ?_) hfin
    exact congrArg Finset.card (Finset.filter_congr fun v _ => Iff.rfl)

/-- **L6e (frozen statement `L6eStmt`)**: `HallPlyR 12960` at every `zs ⊇ zsStop` and every `ps`, from
L6a–d and `ClsBudgetsW`. -/
theorem l6e {P : DisorderLaw} {γ : ℝ} {KA p' : ℝ} : L6eStmt Crec P γ KA p' := by
  intro hγ hK hp hA hB hC hD zs ps hz hBud
  exact l6e_of (zsQ Crec P γ) (clockPlyW_of_R (QRL6F.clockPly_of_cd hC hD hγ)) hγ (hA hγ zs ps) (hB hγ hK hp zs ps) hz hBud

end Rows

end QRL6E
