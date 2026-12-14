import imbrie.QUTreeCover
import imbrie.QUY1F3
import imbrie.QUY1Sharp
import imbrie.QPT2Cover
import imbrie.QUBxTree

/-! # QUTreeF3 · the run-side tree bounds at the assembly's family `F3`, closed

Round QA against upstream (2026-12-07), task TREE. Log: `imbrie/QU_TREE_log.md` §5.

At `QXFinal3.F3 P q` (`FC.LegalRunHyp` from `QXFinal.legal_X`, `s = 3`), for every `γ` in range:
* `s_le_F3` (`s = 3 ≤ 12`);
* for FIBER (`BX_workorder3.md` §3, "QUY1 (3.1) at T\* (`W ≤ 3Δ ≤ 3n/20`)"): `defT_F3`
  (`Δ ≤ n/20` at every capped shell) and `wMass_F3` (every weak-stop family of the principal tree in
  the classes at `θ = 2/3` has mass `≤ 3Δ ≤ 3n/20`), with no hypothesis but the stop family;
* generic versions at a constant record (`s_le_F3g`, `defT_F3g`, `wMass_F3g`). -/

set_option autoImplicit false

noncomputable section
open ImbrieModel PX QPT2Cover QUBxTree

namespace QUTreeF3

variable (P : DisorderLaw) (q : QXFinal3.Par)

/-- `s = 3 ≤ 12` at `F3`. -/
theorem s_le_F3 (γ : ℝ) : ((QXFinal3.F3 P q).P γ).s ≤ 12 := by
  rw [QUY1F3.P_F3]
  show 3 ≤ 12
  norm_num

/-- **CP2-B (1.2) at `F3`, closed**: the defect of the principal tree of every actual capped shell is
`Δ = n − |I_root|/s ≤ n/20`. -/
theorem defT_F3 {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx}
    (hcap : CapFail (QXFinal3.F3 P q) γ L ω j i t) :
    QUY1Tree.defT ((runTrees (QXFinal3.F3 P q) γ ω L j).ord i)
        (QUY1Tree.rootCell (St (QXFinal3.F3 P q) γ ω L j)) ((QXFinal3.F3 P q).P γ).s ≤
      1 / 20 * grade (QXFinal3.F3 P q) γ ω L j i := by
  have h := QXFinal.legal_X P.densityBound hγ
  have hs : 0 < ((QXFinal3.F3 P q).P γ).s := by have := QUY1F3.s_F3 P q γ; omega
  exact QUY1Defect.defT_le h hcap (QUY1F3.kc_F3 P q γ) hs h.valid.a_mono.monotone
    (QUY1F3.beta_F3 P q γ) (by norm_num) (QUTreeCover.cover_run h hcap.1 L j i)

/-- **CP2-B (3.1) at T\*, closed** (the input "`W ≤ 3Δ ≤ 3n/20`" of FIBER): at every actual capped
shell of `F3`, every weak-stop family of the principal tree in the classes at `θ = 2/3` (one root
cell, fully covered, `2/3`-dense; `QUY1Sharp.Stops23`) has mass `≤ 3n/20`. -/
theorem wMass_F3 {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx}
    (hcap : CapFail (QXFinal3.F3 P q) γ L ω j i t) {Fs : Finset (List ℕ)}
    (hF : QUY1Sharp.Stops23 ((runTrees (QXFinal3.F3 P q) γ ω L j).ord i)
      (QUY1Tree.rootCell (St (QXFinal3.F3 P q) γ ω L j)) ((QXFinal3.F3 P q).P γ).s (2 / 3) Fs) :
    (QUY1Tree.wMass ((runTrees (QXFinal3.F3 P q) γ ω L j).ord i) Fs : ℝ) ≤
      3 / 20 * grade (QXFinal3.F3 P q) γ ω L j i := by
  have h := QXFinal.legal_X P.densityBound hγ
  have hfr := QUY1Sharp.frontier_AT_23 _ _ (QUY1F3.s_F3 P q γ)
    (QUTreeLeaf.leaf_run h hcap.1 L j i) (θ := 2 / 3) (by norm_num) le_rfl hF
  have hd := defT_F3 P q hγ hcap
  calc (QUY1Tree.wMass ((runTrees (QXFinal3.F3 P q) γ ω L j).ord i) Fs : ℝ)
      ≤ 2 / (2 / 3) * QUY1Tree.defT ((runTrees (QXFinal3.F3 P q) γ ω L j).ord i)
          (QUY1Tree.rootCell (St (QXFinal3.F3 P q) γ ω L j)) ((QXFinal3.F3 P q).P γ).s := hfr
    _ ≤ 2 / (2 / 3) * (1 / 20 * grade (QXFinal3.F3 P q) γ ω L j i) :=
        mul_le_mul_of_nonneg_left hd (by norm_num)
    _ = 3 / 20 * grade (QXFinal3.F3 P q) γ ω L j i := by ring

end QUTreeF3

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QUTreeF3
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable (P : DisorderLaw) (q : QXFinal3.Par)

theorem s_le_F3g (γ : ℝ) : ((QXFinal3.F3g Crec P q).P γ).s ≤ 12 := by
  rw [(QUY1F3.P_F3g (Crec := Crec))]
  show 3 ≤ 12
  norm_num

theorem defT_F3g {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (QXFinal3.F3g Crec P q) γ ω L j).aIdx}
    (hcap : CapFail (QXFinal3.F3g Crec P q) γ L ω j i t) :
    QUY1Tree.defT ((runTrees (QXFinal3.F3g Crec P q) γ ω L j).ord i)
        (QUY1Tree.rootCell (St (QXFinal3.F3g Crec P q) γ ω L j)) ((QXFinal3.F3g Crec P q).P γ).s ≤
      1 / 20 * grade (QXFinal3.F3g Crec P q) γ ω L j i := by
  have h := QXFinal.legal_X P.densityBound hγ
  have hs : 0 < ((QXFinal3.F3g Crec P q).P γ).s := by have := (QUY1F3.s_F3g (Crec := Crec)) P q γ; omega
  exact QUY1Defect.defT_le h hcap (QUY1F3.kc_F3g (Crec := Crec) P q γ) hs h.valid.a_mono.monotone
    (QUY1F3.beta_F3g (Crec := Crec) P q γ) (by norm_num) (QUTreeCover.cover_run h hcap.1 L j i)

theorem wMass_F3g {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (QXFinal3.F3g Crec P q) γ ω L j).aIdx}
    (hcap : CapFail (QXFinal3.F3g Crec P q) γ L ω j i t) {Fs : Finset (List ℕ)}
    (hF : QUY1Sharp.Stops23 ((runTrees (QXFinal3.F3g Crec P q) γ ω L j).ord i)
      (QUY1Tree.rootCell (St (QXFinal3.F3g Crec P q) γ ω L j)) ((QXFinal3.F3g Crec P q).P γ).s (2 / 3) Fs) :
    (QUY1Tree.wMass ((runTrees (QXFinal3.F3g Crec P q) γ ω L j).ord i) Fs : ℝ) ≤
      3 / 20 * grade (QXFinal3.F3g Crec P q) γ ω L j i := by
  have h := QXFinal.legal_X P.densityBound hγ
  have hfr := QUY1Sharp.frontier_AT_23 _ _ (QUY1F3.s_F3g (Crec := Crec) P q γ)
    (QUTreeLeaf.leaf_run h hcap.1 L j i) (θ := 2 / 3) (by norm_num) le_rfl hF
  have hd := defT_F3g P q hγ hcap
  calc (QUY1Tree.wMass ((runTrees (QXFinal3.F3g Crec P q) γ ω L j).ord i) Fs : ℝ)
      ≤ 2 / (2 / 3) * QUY1Tree.defT ((runTrees (QXFinal3.F3g Crec P q) γ ω L j).ord i)
          (QUY1Tree.rootCell (St (QXFinal3.F3g Crec P q) γ ω L j)) ((QXFinal3.F3g Crec P q).P γ).s := hfr
    _ ≤ 2 / (2 / 3) * (1 / 20 * grade (QXFinal3.F3g Crec P q) γ ω L j i) :=
        mul_le_mul_of_nonneg_left hd (by norm_num)
    _ = 3 / 20 * grade (QXFinal3.F3g Crec P q) γ ω L j i := by ring

end QUTreeF3
