import imbrie.QRYCDist
import imbrie.QRYS
import imbrie.EndpointPivotSharp
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QXFinal3
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertYC
import imbrie.QUY2Erase
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QPBXTCLinkF3
import imbrie.QPSpineSel

/-! # QRCI · truth checks of the class leaves M7 (`ClsBudgetsW`), M9 L6 (`HallCapR`), M10 (`InertSelWg`)

Round of 2026-12-09, prefix `QRCI`. Log: `QR_CI_log.md`; work order: `QRCI_workorder.md`. New file; no
existing file edited.

**§1 M10.** The inert predicate `ι` of the top theorem `QR3P.qaStatement_3P_top` is a free parameter, and the
rest of the top reads `G.inert` only NEGATIVELY: through `ReadCov` inside `AdmP`, a hypothesis of the `geo`
statements (`HomRG`, `FrozenRowsJD`, ...), which no proved lemma reads. At `ι = ⊤` the leaf holds outright:
`inertSelWg_top`. At `ι = ⊤`, `ReadCov` is trivial (`readCov_top`), so `AdmP = GeoOKP ∧ True`: the inertness
content moves, unchanged, into M12 (`FrozenRowsJD` at `geoI ⊤`, over every keep).

**§2 M9 L6.** `hallCapP_of_ply`: Hall data with `D' ≥ 3P` slots from a length-bin ply `P` of the rows'
"component intervals" (`EndpointPivot.Sharp.exists_endpoint_assignment_sharp`). Frozen: `HallPlyP` (pure),
`HallPlyR` (physical). `hallCapR_of_ply`: `HallCapR` from `HallPlyR P` when `3P ≤ D'`, `2D' ≤ G_H`.

**§3 M7.** The oracles empty every budget class but `preb`: at `ps = ⊤` (`psTop`) every non-root node is
`preb`, so zero-span, thin, `P_*` and short are empty (`clsBudgetsW_psTop`), the record of `selY` has no rows
(`recY_rows_psTop`), and `HallSlotsW` holds vacuously (`hallSlotsW_psTop`). So at `ps = ⊤` the whole class
package except `ActWinR`, `TagNodupR` is ONE inequality, `BudPrebR` at `psTop` (`clsInputsRg_of_psTop`). Whether
that inequality holds is open (log §3: it needs the total grade of all copies of a term `≲ 214 n`; the
manuscript's "`O(n)` rather than `n log n`" suggests it fails for large `n`; unverified).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPBXT
  QPBXTC QPBXTCStop QXFinal3

namespace QRCI

open PX.FH CLEx QPBXTCCert QPBXTCCertP QPBXTCCertYC QUY2Erase QPBXTCCls QPClsWin QPBXTCLink QPSpine QRYCDist

/-! ## 1. M10: `InertSelWg` at `ι = ⊤` -/

section M10

/-- The trivial inert predicate. -/
def iTop : T2Class → KRow → PX.FH.BirthRec → Prop := fun _ _ _ => True

/-- **`ReadCov` is trivial at `ι = ⊤`** (every geometry `geoI F γ ⊤`). -/
theorem readCov_top (F : RuleFam) (γ : ℝ) (c : T2Class) : ReadCov (geoI F γ iTop) c :=
  fun _ _ _ _ _ => Or.inr trivial

/-- At `ι = ⊤`, `AdmP` is `GeoOKP`. -/
theorem admP_top_iff {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    {C : I1BRun.Consts} {dstar : ℝ} (P : Plan T F γ L e n c C dstar) :
    AdmP (geoI F γ iTop) P ↔ GeoOKP (geoI F γ iTop) P :=
  ⟨fun h => h.1, fun h => ⟨h, readCov_top F γ c⟩⟩

/-- **M10 at `ι = ⊤` (proved)**: the `inert` field of `QR3P.TopInputs3P` holds at the constant predicate. -/
theorem inertSelWg_top (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) (γ : ℝ) :
    (QRYS.InertSelWg Crec) P γ (geoI (F3g Crec P QUConst.qStar) γ iTop) :=
  by unfold QRYS.InertSelWg QRNV.YInertSel; intros; exact trivial

/-- The `inert` field in the shape `QR3P.TopInputs3P` asks for, at `ι γ = ⊤`. -/
theorem inert_field_top (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) :
    ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      (QRYS.InertSelWg Crec) P γ (geoI (F3g Crec P QUConst.qStar) γ ((fun _ => iTop) γ)) :=
  fun γ _ => inertSelWg_top Crec P γ

end M10

/-! ## 2. M9 L6: Hall data from a length-bin ply -/

section M9

/-- **Length-bin ply of the component intervals (pure, frozen)**: some position `rep U ∈ ℤ` per component
such that each row's interval `[rep U_left, rep U_right + 1)` is nonempty and these intervals have length-bin
ply `≤ P` (`EndpointPivot.BinPly`). Any `rep` will do; it is a free choice of the prover. -/
def HallPlyP (c : T2Class) (cs : List PX.FH.BirthRec) (KA : ℝ) (tg : PX.FH.BirthRec → ℕ) (P : ℕ) : Prop :=
  ∃ rep : Set ℤ → ℤ,
    (∀ v : Fin c.rows.length, rep (Reg cs KA tg (endS (c.rows.get v) false)) <
      rep (Reg cs KA tg (endS (c.rows.get v) true)) + 1) ∧
    EndpointPivot.BinPly (fun v : Fin c.rows.length => rep (Reg cs KA tg (endS (c.rows.get v) false)))
      (fun v => rep (Reg cs KA tg (endS (c.rows.get v) true)) + 1) P

/-- **Hall data from the ply (proved)**: `3P ≤ D'` slots suffice (sharp Hall assignment). -/
theorem hallCapP_of_ply {c : T2Class} {cs : List PX.FH.BirthRec} {KA : ℝ} {tg : PX.FH.BirthRec → ℕ}
    {P D' : ℕ} (h : HallPlyP c cs KA tg P) (hD : 3 * P ≤ D') : HallCapP c cs KA tg D' := by
  obtain ⟨rep, hpos, hply⟩ := h
  obtain ⟨side, slot, hs⟩ :=
    EndpointPivot.Sharp.exists_endpoint_assignment_sharp _ _ hpos P D' hply hD
  refine ⟨side, slot, fun v w hsd hsl hne hR => hne (hs v w hsd hsl ?_)⟩
  have hR' : Reg cs KA tg (endS (c.rows.get v) (side v)) = Reg cs KA tg (endS (c.rows.get w) (side v)) := by
    rw [hR, hsd]
  unfold EndpointPivot.endOf
  rw [← hsd]
  cases hsv : side v
  · rw [hsv] at hR'; simp only [Bool.cond_false]; rw [hR']
  · rw [hsv] at hR'; simp only [Bool.cond_true]; rw [hR']

section Phys
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (k : YConsts) (pr : ClsPar) (zs ps : ZsO F γ)

/-- **`HallPlyR` (frozen, physical)**: the kept record of `selY k (clsW pr zs ps)` has component intervals of
length-bin ply `≤ P` at every surviving term of every capped shell. -/
def HallPlyR (P : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        HallPlyP (recY F γ k (clsW F γ pr zs ps) L ω j i t τ) (csW F γ ω j i τ) pr.KA (tgF F γ) P

variable {F γ cut k pr zs ps}

/-- **L6 from the ply (proved)**: `HallCapR` from `HallPlyR P` for any `D'` with `0 < D'`, `3P ≤ D'`,
`2D' ≤ G_H`. At `G_H = 77760` the largest admissible ply is `P = 12960` (`D' = 38880`). -/
theorem hallCapR_of_ply {T2 : T2Par} {P D' : ℕ} (hD0 : 0 < D') (hD : 3 * P ≤ D')
    (hGH : 2 * D' ≤ (kOf T2 F γ).GH) (h : HallPlyR F γ cut k pr zs ps P) :
    HallCapR F γ cut T2 k pr zs ps :=
  fun L ω j i t hf τ hτ hne => ⟨D', hD0, hGH, hallCapP_of_ply (h L ω j i t hf τ hτ hne) hD⟩

end Phys

end M9

/-! ## 3. M7: the oracle `ps = ⊤` empties every class but `preb` -/

section M7
variable {F : RuleFam} {γ : ℝ} {cut : CutFam F γ} {k : YConsts}

/-- The prebirth oracle that answers yes everywhere. -/
def psTop (F : RuleFam) (γ : ℝ) : ZsO F γ := fun _ _ _ _ _ _ _ => True

/-- At `ps = ⊤` a node's class is `outer` (the root) or `preb`. -/
theorem clsW_psTop {pr : ClsPar} {zs : ZsO F γ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (τ : CLEx L) (σ : SInfo L) :
    clsW F γ pr zs (psTop F γ) L ω j i t τ σ = some .outer ∨
      clsW F γ pr zs (psTop F γ) L ω j i t τ σ = some .preb := by
  unfold clsW clsNW psTop
  by_cases h1 : rootInfo τ = some σ
  · left; simp [h1]
  · right; simp [h1]

/-- At `ps = ⊤` the effective class is `none` (grade `0`), `small`, `outer` or `preb`. -/
theorem effF_psTop {pr : ClsPar} {zs : ZsO F γ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (τ : CLEx L) (σ : SInfo L) {d : Del}
    (h : effF (i := i) (t := t) k (clsW F γ pr zs (psTop F γ)) τ σ = some d) :
    d = .outer ∨ d = .small ∨ d = .preb := by
  unfold effF effC at h
  split_ifs at h with h0 h1 h2
  · exact Or.inr (Or.inl (Option.some.inj h).symm)
  · rcases clsW_psTop (pr := pr) (zs := zs) (i := i) (t := t) τ σ with e | e
    · rw [e] at h; exact Or.inl (Option.some.inj h).symm
    · rw [e] at h; exact Or.inr (Or.inr (Option.some.inj h).symm)

/-- **The empty ply certificate.** -/
def plyEmpty {ι : Type} {S : Finset ι} (hS : S = ∅) (c : ι → ℕ) (P0 : ℕ) {B n : ℝ} (hB : 0 ≤ B * n) :
    PlyCert S c P0 B n where
  α := PUnit
  A := ∅
  anc := fun _ => PUnit.unit
  X := fun _ => 0
  mem := by intro i hi; simp [hS] at hi
  cap := by intro i hi; simp [hS] at hi
  X_nonneg := by intro a ha; simp at ha
  ply := by intro a ha; simp at ha
  budget := by simpa using hB

theorem clsSet_psTop_empty {pr : ClsPar} {zs : ZsO F γ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (τ : CLEx L) (d : Del)
    (hd : d ≠ .outer ∧ d ≠ .small ∧ d ≠ .preb) :
    clsSet (tagF (F := F) (γ := γ) ω τ) (effF (i := i) (t := t) k (clsW F γ pr zs (psTop F γ)) τ) d = ∅ := by
  refine Finset.filter_false_of_mem fun x _ hx => ?_
  rcases effF_psTop (k := k) τ _ hx with e | e | e
  · exact hd.1 e
  · exact hd.2.1 e
  · exact hd.2.2 e

/-- **M7 at `ps = ⊤` (proved)**: `ClsBudgetsW` is the prebirth clause alone (any `zs`, `pr`). -/
theorem clsBudgetsW_psTop {pr : ClsPar} {zs : ZsO F γ}
    (hk : 0 ≤ 4 * k.Cch * k.q0 ∧ 0 ≤ 8 * k.Cθ ∧ 0 ≤ k.Bsh)
    (hP : BudPrebR F γ cut k (clsW F γ pr zs (psTop F γ))) :
    ClsBudgetsW F γ cut k pr zs (psTop F γ) := by
  have hn : ∀ {L : ℕ} {ω : Disorder} {j : ℕ} (i : (St F γ ω L j).ord.idx), (0 : ℝ) ≤ (grade F γ ω L j i : ℝ) :=
    fun _ => Nat.cast_nonneg _
  refine ⟨fun L ω j i t _ τ _ _ => ?_, hP, fun L ω j i t _ τ _ _ => ?_, fun L ω j i t _ τ _ _ => ?_,
    fun L ω j i t _ τ _ _ => ?_⟩
  · exact ⟨plyEmpty (clsSet_psTop_empty τ .zspan (by decide)) _ _ (mul_nonneg hk.1 (hn i))⟩
  · exact ⟨plyEmpty (clsSet_psTop_empty τ .thin (by decide)) _ _ (mul_nonneg hk.2.1 (hn i))⟩
  · exact ⟨plyEmpty (clsSet_psTop_empty τ .pstar (by decide)) _ _ (mul_nonneg zero_le_one (hn i))⟩
  · change ∑ x ∈ clsSet _ _ .short, (gr _ x : ℝ) ≤ k.Bsh * _
    rw [clsSet_psTop_empty τ .short (by decide), Finset.sum_empty]
    exact mul_nonneg hk.2.2 (hn i)

/-- **At `ps = ⊤` the kept record is empty** (given the budgets and positive grades). -/
theorem recY_rows_psTop {pr : ClsPar} {zs : ZsO F γ} (hGP : GradePosR F γ cut)
    (hB : ClsBudgetsW F γ cut k pr zs (psTop F γ)) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t) {τ : CLEx L}
    (hτ : τ ∈ ltYCx F γ cut L ω j i t) (hne : lEvalC τ ≠ 0) :
    (recY F γ k (clsW F γ pr zs (psTop F γ)) L ω j i t τ).rows = [] := by
  obtain ⟨hO, hZ, hP, hT, hS, hSh⟩ := clsBudgets_of_W hB
  refine List.eq_nil_iff_forall_not_mem.mpr fun r hr => ?_
  obtain ⟨x, hx, -, hsel⟩ := rec_row_tagged hτ hr
  have hnone := (selY_keep_iff F γ cut k _ hO hZ hP hT hS hSh hf hτ hne x.1).mp hsel
  have hg := hGP L ω j i t hf τ hτ hne x hx
  unfold effF effC at hnone
  split_ifs at hnone with h0 h1 h2
  · omega
  · rcases clsW_psTop (pr := pr) (zs := zs) (i := i) (t := t) τ x.1 with e | e <;> rw [e] at h2 <;>
      exact absurd h2 (by simp)
  · rcases clsW_psTop (pr := pr) (zs := zs) (i := i) (t := t) τ x.1 with e | e <;> rw [e] at hnone <;>
      exact absurd hnone (by simp)

/-- **`HallSlotsW` is vacuous at `ps = ⊤`** (no kept rows). -/
theorem hallSlotsW_psTop {T2 : T2Par} {G : DRGeoP} {pr : ClsPar} {zs : ZsO F γ} {u v' K δ0 : ℝ}
    (hGH : 0 < (kOf T2 F γ).GH) (hCs : 0 ≤ (kOf T2 F γ).Csig) (hGP : GradePosR F γ cut)
    (hB : ClsBudgetsW F γ cut k pr zs (psTop F γ)) :
    HallSlotsW F γ cut T2 G k pr zs (psTop F γ) u v' K δ0 := by
  intro L ω j i t hf τ hτ hne
  have hemp : ∀ v : Fin (recY F γ k (clsW F γ pr zs (psTop F γ)) L ω j i t τ).rows.length, False := by
    intro v
    have h0 := recY_rows_psTop hGP hB hf hτ hne
    have := v.2
    simp only [h0, List.length_nil] at this
    omega
  let H : HallD T2 F γ (recY F γ k (clsW F γ pr zs (psTop F γ)) L ω j i t τ) (csW F γ ω j i τ) pr.KA (tgF F γ) :=
    { D := (kOf T2 F γ).GH, D_pos := hGH, D_le := le_rfl, side := fun v => (hemp v).elim,
      grp := fun v => (hemp v).elim, pos := fun v => (hemp v).elim, pos_inj := fun v => (hemp v).elim,
      sep := fun v => (hemp v).elim }
  refine ⟨H, fun own _ => ⟨fun v => (hemp v).elim, ?_, fun v => (hemp v).elim, fun v => (hemp v).elim⟩⟩
  rw [Finset.sum_eq_zero (fun v _ => (hemp v).elim)]
  push_cast
  exact mul_nonneg hCs (Nat.cast_nonneg _)

end M7

/-! ## 4. M7 + M9 at F3g: the class package at `ps = ⊤` -/

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **The class package at `ps = ⊤`** (`QRYC.ClsInputsRg`, hence `ClsInputsEg` by `QRYC.clsInputsEg_of_Rg`)
from `K_A ≥ cQneed`, `ActWinR`, `TagNodupR` and the ONE inequality `BudPrebR` at `psTop`, given the two sign
facts of `T3g`'s constants. -/
theorem clsInputsRg_of_psTop {P : DisorderLaw} {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (G : DRGeoP) {KA p' : ℝ} (hK : QPDRP9.cQneed (F3g Crec P QUConst.qStar) ≤ KA)
    (hGH : 0 < (kOf (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ).GH)
    (hCs : 0 ≤ (kOf (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ).Csig)
    (hA : ActWinR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)))
    (hT : TagNodupR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)))
    (zs : ZsO (F3g Crec P QUConst.qStar) γ)
    (hP : BudPrebR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (QPBXY.kTg Crec)
      (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') zs (psTop (F3g Crec P QUConst.qStar) γ))) :
    QRYC.ClsInputsRg Crec P γ G := by
  have hk : 0 ≤ 4 * (QPBXY.kTg Crec).Cch * (QPBXY.kTg Crec).q0 ∧ 0 ≤ 8 * (QPBXY.kTg Crec).Cθ ∧
      0 ≤ (QPBXY.kTg Crec).Bsh := by
    refine ⟨by norm_num [QPBXY.kTg, QPBXY.kT], by norm_num [QPBXY.kTg, QPBXY.kT], ?_⟩
    exact QRPC.Adm.Bsh_nonneg
  have hB := clsBudgetsW_psTop hk hP
  exact ⟨KA, p', hK, hA, hT, zs, psTop _ γ, hB,
    hallSlotsW_psTop hGH hCs (gradePosR_F3g P QUConst.qStar hγ _) hB⟩

/-- `clsInputsRg_of_psTop` with the sign facts of `T3g` discharged (`G_H = 77760`, `C_Σ = 45742`). -/
theorem clsInputsRg_of_psTop' {P : DisorderLaw} {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (G : DRGeoP) {KA p' : ℝ} (hK : QPDRP9.cQneed (F3g Crec P QUConst.qStar) ≤ KA)
    (hA : ActWinR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)))
    (hT : TagNodupR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)))
    (zs : ZsO (F3g Crec P QUConst.qStar) γ)
    (hP : BudPrebR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (QPBXY.kTg Crec)
      (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') zs (psTop (F3g Crec P QUConst.qStar) γ))) :
    QRYC.ClsInputsRg Crec P γ G :=
  clsInputsRg_of_psTop hγ G hK (QPConstEx.K2g_legal Crec _).GH_pos
    (by simp only [kOf, T3g, QPConstEx.T2ofg, QPConstEx.K2g, QPConstEx.K2, QPConstEx.CsigT2]; norm_num)
    hA hT zs hP

end F3g

end QRCI
