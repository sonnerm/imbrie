import imbrie.QRCI
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QXFinal3
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertYC
import imbrie.QUY2Erase
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QPGeoFzNum
import imbrie.QPBXTCLinkF3

/-! # QRCIO1 · O1: is `BudPrebR(psTop)` true? What pays Type II on a rowless record?

Round of 2026-12-09, item O1 of `QRCI_workorder.md`. Log: `QR_CIO1_log.md`. New file; no existing file edited.

**§1 The prebirth clause bounds the total grade (proved).** For every classification, `BudPrebR` gives, at every
surviving term, `Σ_{preb copies} grade ≤ 4 P₀ (2 C_A C_G) n` (`preb_grade_sum_le`, from `PlyCert.cost_le`). At
`ps = ⊤` the preb copies are exactly the copies of non-root nodes of grade `> n₀` (`mem_preb_psTop`), so
`BudPrebR(psTop)` forces `E_{>n₀} := Σ_{non-root copies, grade > n₀} grade ≤ 4955.3 n` at `kTg`
(`psTop_grade_sum_le`). Hence ONE heavy surviving term at one capped shell refutes it
(`HeavyTermO1`, `not_budPrebR_psTop_of_heavy`). `BudPrebR(psTop)` is the strongest prebirth clause: it implies
`BudPrebR` at every oracle (`budPrebR_mono`, `budPrebR_of_psTop`).

**§2 A rowless class has an empty event (proved).** `classEv … c n = ∅` when `c.rows = []` and the rowless
envelope `ε^{−(ρ+κC_E)n} τ₀^{−⌊Vn⌋}` is at most the threshold `e^{−Cn} ε^{−n}` (`classEv_rows_nil`). At `ps = ⊤`
every record is rowless (`QRCI.recY_rows_psTop`), so the cover can only be proved by showing that no capped shell
exists: the whole Type II estimate is then paid by the deterministic per-term bound plus the Y budget.

**§3 The partial oracle (frozen, not proved).** `psWin H`: a non-root node is `preb` by oracle iff its grade is
within `2^H` of the root's. `PartialO1 H` is the class package at `ps = psWin H` minus `ActWinR`, `TagNodupR`;
`clsInputsRg_of_partialO1` gives `ClsInputsRg` from it. The log explains why it is NOT recommended at the frozen
`B = 2C_AC_G` (the paper's prebirth set already uses all of `B` in the worst case). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPBXT
  QPBXTC QPBXTCStop QXFinal3

namespace QRCI

open PX.FH CLEx QPBXTCCertP QPBXTCCertYC QUY2Erase QPBXTCCls QPClsWin QPGeoFz QPBXTCLink

/-! ## 1. The prebirth clause bounds the total grade -/

section Sum
variable {F : RuleFam} {γ : ℝ} {cut : CutFam F γ} {k : YConsts}

/-- **Necessary condition of every prebirth clause** (any classification): at each surviving term the preb
copies have total grade `≤ 4 P₀ · (2 C_A C_G) n` (`PlyCert.cost_le`; erased copies have grade `≥ 1`). -/
theorem preb_grade_sum_le {cls : YClassR F γ} (h : BudPrebR F γ cut k cls) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t)
    {τ : CLEx L} (hτ : τ ∈ ltYCx F γ cut L ω j i t) (hne : lEvalC τ ≠ 0) :
    ∑ x ∈ clsSet (tagF (F := F) (γ := γ) ω τ) (effF (i := i) (t := t) k cls τ) .preb,
        (gr (tagF (F := F) (γ := γ) ω τ) x : ℝ) ≤
      4 * k.P0 * (2 * k.CA * k.CG * grade F γ ω L j i) := by
  obtain ⟨Y⟩ := h L ω j i t hf τ hτ hne
  refine Y.cost_le fun x hx => ?_
  exact effC_pos k _ _ _ (Finset.mem_filter.mp hx).2

/-- **The effective class at `ps = ⊤` is `preb` iff the node is not the root and has grade `> n₀`.** -/
theorem effF_psTop_preb_iff {pr : ClsPar} {zs : ZsO F γ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (τ : CLEx L) (σ : SInfo L) :
    effF (i := i) (t := t) k (clsW F γ pr zs (psTop F γ)) τ σ = some .preb ↔
      k.n0 < σ.grade ∧ rootInfo τ ≠ some σ := by
  show effC k (clsW F γ pr zs (psTop F γ) L ω j i t τ σ) σ = some .preb ↔ _
  by_cases hr : rootInfo τ = some σ
  · have e : clsW F γ pr zs (psTop F γ) L ω j i t τ σ = some .outer := by
      unfold clsW clsNW; simp [hr]
    rw [e]
    unfold effC
    constructor
    · intro h; split_ifs at h <;> simp_all
    · intro h; exact absurd hr h.2
  · have e : clsW F γ pr zs (psTop F γ) L ω j i t τ σ = some .preb := by
      unfold clsW clsNW psTop; simp [hr]
    rw [e]
    unfold effC
    split_ifs with h0 h1 <;> simp_all

/-- **The preb copies at `ps = ⊤`**: exactly the copies of non-root nodes of grade `> n₀`. -/
theorem mem_preb_psTop {pr : ClsPar} {zs : ZsO F γ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (τ : CLEx L)
    (x : Fin (tagF (F := F) (γ := γ) ω τ).length) :
    x ∈ clsSet (tagF (F := F) (γ := γ) ω τ) (effF (i := i) (t := t) k (clsW F γ pr zs (psTop F γ)) τ) .preb ↔
      k.n0 < ((tagF (F := F) (γ := γ) ω τ).get x).1.grade ∧
        rootInfo τ ≠ some ((tagF (F := F) (γ := γ) ω τ).get x).1 := by
  simp only [clsSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact effF_psTop_preb_iff τ _

/-- **`BudPrebR(psTop)` bounds the total grade of all non-root copies of grade `> n₀`** by `4P₀(2C_AC_G) n`
(`4955.3 n` at `kT`/`kTg`). -/
theorem psTop_grade_sum_le {pr : ClsPar} {zs : ZsO F γ}
    (h : BudPrebR F γ cut k (clsW F γ pr zs (psTop F γ))) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t)
    {τ : CLEx L} (hτ : τ ∈ ltYCx F γ cut L ω j i t) (hne : lEvalC τ ≠ 0) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin (tagF (F := F) (γ := γ) ω τ).length =>
          k.n0 < ((tagF (F := F) (γ := γ) ω τ).get x).1.grade ∧
            rootInfo τ ≠ some ((tagF (F := F) (γ := γ) ω τ).get x).1),
        (((tagF (F := F) (γ := γ) ω τ).get x).1.grade : ℝ) ≤
      4 * k.P0 * (2 * k.CA * k.CG * grade F γ ω L j i) := by
  have e : clsSet (tagF (F := F) (γ := γ) ω τ)
      (effF (i := i) (t := t) k (clsW F γ pr zs (psTop F γ)) τ) .preb =
      Finset.univ.filter (fun x : Fin (tagF (F := F) (γ := γ) ω τ).length =>
        k.n0 < ((tagF (F := F) (γ := γ) ω τ).get x).1.grade ∧
          rootInfo τ ≠ some ((tagF (F := F) (γ := γ) ω τ).get x).1) := by
    ext x
    rw [mem_preb_psTop τ x]
    simp
  have h1 := preb_grade_sum_le h hf hτ hne
  rw [e] at h1
  exact h1

/-- **A heavy term (frozen refutation shape)**: one surviving term of one capped shell whose non-root copies of
grade `> n₀` have total grade above `4P₀(2C_AC_G) n`. CP2-B §4 allows up to `3n` per stage (antichain ≤ n, ≤ 3
copies), so a term nested through `J` stages can carry `≈ 3nJ`; the hierarchical estimate of the log puts the
first heavy term at `J ≳ 1650` stages (`n ≳ 10^{380}`), the first term without ANY certificate at `J ≈ 870`
(`n ≈ 10^{202}`). Not exhibited on a run. -/
def HeavyTermO1 (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (k : YConsts) : Prop :=
  ∃ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t ∧ ∃ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 ∧
      4 * k.P0 * (2 * k.CA * k.CG * grade F γ ω L j i) <
        ∑ x ∈ Finset.univ.filter (fun x : Fin (tagF (F := F) (γ := γ) ω τ).length =>
            k.n0 < ((tagF (F := F) (γ := γ) ω τ).get x).1.grade ∧
              rootInfo τ ≠ some ((tagF (F := F) (γ := γ) ω τ).get x).1),
          (((tagF (F := F) (γ := γ) ω τ).get x).1.grade : ℝ)

/-- **One heavy term refutes `BudPrebR(psTop)`** (every `pr`, `zs`). -/
theorem not_budPrebR_psTop_of_heavy (hH : HeavyTermO1 F γ cut k) (pr : ClsPar) (zs : ZsO F γ) :
    ¬ BudPrebR F γ cut k (clsW F γ pr zs (psTop F γ)) := by
  intro h
  obtain ⟨L, ω, j, i, t, hf, τ, hτ, hne, hlt⟩ := hH
  exact absurd (psTop_grade_sum_le h hf hτ hne) (not_le.mpr hlt)

/-- **The prebirth clause is monotone in the oracle**: a larger `ps` puts more copies into `preb`. -/
theorem budPrebR_mono {pr : ClsPar} {zs ps ps' : ZsO F γ}
    (hle : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx)
      (τ : CLEx L) (σ : SInfo L), ps L ω j i t τ σ → ps' L ω j i t τ σ)
    (h : BudPrebR F γ cut k (clsW F γ pr zs ps')) : BudPrebR F γ cut k (clsW F γ pr zs ps) := by
  intro L ω j i t hf τ hτ hne
  obtain ⟨Y⟩ := h L ω j i t hf τ hτ hne
  refine ⟨plyComap Y _ _ id Function.injective_id (fun x hx => ?_) (fun _ _ => rfl)⟩
  simp only [clsSet, Finset.mem_filter, Finset.mem_univ, true_and, id] at hx ⊢
  have key : ∀ σ : SInfo L, clsW F γ pr zs ps L ω j i t τ σ = some .preb →
      clsW F γ pr zs ps' L ω j i t τ σ = some .preb := by
    intro σ hσ
    unfold clsW clsNW at hσ ⊢
    by_cases h1 : rootInfo τ = some σ
    · simp [h1] at hσ
    · have h2 : PrebN (histF F γ L ω j i) σ ∨ ps L ω j i t τ σ := by
        by_contra h2
        rw [not_or] at h2
        simp only [h1, h2.1, h2.2, or_self, ↓reduceIte] at hσ
        split_ifs at hσ <;> simp at hσ
      have h2' : PrebN (histF F γ L ω j i) σ ∨ ps' L ω j i t τ σ :=
        h2.imp id (hle L ω j i t τ σ)
      simp [h1, h2']
  show effC k (clsW F γ pr zs ps' L ω j i t τ _) _ = some .preb
  change effC k (clsW F γ pr zs ps L ω j i t τ _) _ = some .preb at hx
  unfold effC at hx ⊢
  split_ifs at hx ⊢ with h0 h1 h2 h3 <;> simp_all

/-- **`BudPrebR(psTop)` is the strongest prebirth clause**: it gives `BudPrebR` at every oracle. -/
theorem budPrebR_of_psTop {pr : ClsPar} {zs : ZsO F γ} (ps : ZsO F γ)
    (h : BudPrebR F γ cut k (clsW F γ pr zs (psTop F γ))) : BudPrebR F γ cut k (clsW F γ pr zs ps) :=
  budPrebR_mono (fun _ _ _ _ _ _ _ _ => trivial) h

end Sum

/-! ## 2. A rowless class has an empty event -/

section Rowless

/-- **The event of a class with no kept rows is empty** once the rowless envelope `ε^{−(ρ+κC_E)n} τ₀^{−⌊Vn⌋}`
is at most the threshold `e^{−Cn} ε^{−n}`. (Paper arithmetic, not proved here: this inequality follows from the
price condition `e^{E_*} ε^η ≤ 1`, since `E_* ≥ s(C + V log(1/τ₀))` and `η ≤ s(1 − ρ − κC_E)`.) -/
theorem classEv_rows_nil (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (S Q : Finset ℤ) {c : T2Class} {n : ℕ}
    (h0 : c.rows = [])
    (hZ : (F.P γ).ε ^ (-((kOf T F γ).ρ + (kOf T F γ).κ * (kOf T F γ).CE) * n) *
        (kOf T F γ).τ0 ^ (-(⌊T.K.V * n⌋₊ : ℝ)) ≤ Real.exp (-(kOf T F γ).C * n) * (F.P γ).ε ^ (-(n : ℝ))) :
    classEv T F γ L S Q c n = ∅ := by
  ext ω
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, hlt⟩
  have hE : IsEmpty (Fin c.rows.length) := by rw [h0]; exact Fin.isEmpty'
  have : IsEmpty (Fin (toCert T F γ L S Q c n (bareData S c.rows.length)).rows) := hE
  have hZc : (toCert T F γ L S Q c n (bareData S _)).Z (kOf T F γ) (F.P γ).ε n
      (ImbrieModel.QPT2Moment.sample (toCert T F γ L S Q c n (bareData S _)).coords ω) =
      ENNReal.ofReal ((F.P γ).ε ^ (-((kOf T F γ).ρ + (kOf T F γ).κ * (kOf T F γ).CE) * n) *
        (kOf T F γ).τ0 ^ (-(⌊T.K.V * n⌋₊ : ℝ))) := by
    unfold ImbrieModel.QPT2Moment.CertClass.Z
    rw [Finset.prod_of_isEmpty, mul_one]
    rfl
  rw [hZc] at hlt
  exact absurd (ENNReal.ofReal_le_ofReal hZ) (not_le.mpr hlt)

end Rowless

/-! ## 3. The partial oracle (frozen) -/

section Partial

/-- **The window oracle `psWin H`**: a node is `preb` by oracle iff its grade is within a factor `2^H` of the
root's grade `n` (the top `H` dyadic grade bins below `n`). -/
def psWin (F : RuleFam) (γ : ℝ) (H : ℕ) : ZsO F γ :=
  fun L ω j i _ _ σ => grade F γ ω L j i ≤ 2 ^ H * σ.grade

/-- **`PartialO1 H` (FROZEN, open)**: the class package at the window oracle `ps = psWin H` (budgets of all five
classes and HALL-SLOTS), for some `K_A ≥ cQneed`, `p'`, `zs`. The prebirth class is then `PrebN ∪ window`, at
the frozen `B = 2C_AC_G`. Log §4: not delivered by the paper for `H ≥ 1` in the worst case (the paper's
prebirth set alone already uses all of `B`); kept here so that a budget change can be stated against it. -/
def PartialO1 (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) (γ : ℝ) (G : DRGeoP) (H : ℕ) : Prop :=
  ∃ KA p' : ℝ, QPDRP9.cQneed (F3g Crec P QUConst.qStar) ≤ KA ∧
    ∃ zs : ZsO (F3g Crec P QUConst.qStar) γ,
      ClsBudgetsW (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (QPBXY.kTg Crec)
        (prPaper KA p') zs (psWin (F3g Crec P QUConst.qStar) γ H) ∧
      HallSlotsW (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
        (T3g Crec P QUConst.qStar) G (QPBXY.kTg Crec) (prPaper KA p') zs (psWin (F3g Crec P QUConst.qStar) γ H)
        (uFzg Crec P γ) (vFzg Crec P γ) (KFzg Crec P γ) (δFzg Crec P γ)

/-- **`ClsInputsRg` from the partial oracle** (with `ActWinR`, `TagNodupR`). -/
theorem clsInputsRg_of_partialO1 {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
    {G : DRGeoP} {H : ℕ}
    (hA : ActWinR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)))
    (hT : TagNodupR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)))
    (h : PartialO1 Crec P γ G H) : QRYC.ClsInputsRg Crec P γ G := by
  obtain ⟨KA, p', hK, zs, hB, hH⟩ := h
  exact ⟨KA, p', hK, hA, hT, zs, psWin _ γ H, hB, hH⟩

end Partial

end QRCI
