import imbrie.QLRun
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QRS5W5
import imbrie.QUZkB

/-! # QFTyIAsg · S5 leaf A3 (`QRS5W5.AsgTstStmt`) at `F3g`, Type I input

QA workflow, lead tag TYI, worker W2-asg.  Log `imbrie/QF_TYI_W2-asg.md` / `QF_TYI_Asg_log.md`.

`QRS5W5.AsgTstStmt F par' γ L e` is the metadata assignment clause `QULe.AsgInM` on the FORMAL state after
the pass of clock `k`, at every tested birth, at every point `y ∈ Dr''` of a witnessed row.

Route (all pieces are existing, proved lemmas; no new analytic input):
* `QUZx.asgMR_witA`: `QULh.AsgMR` at the witness sample of the row, from the agreement of the two formal runs
  after the pass on `A k` and the atom reach `ReachAtom (Km k) (A k)`;
* `QUZx.asgMR_any`: `AsgMR` at every input `y` (roster renaming of the completed states after the pass);
* `QUSur.rIso_loc` + `QUZx.asgInM_rIsoP`: from the completed state `passD` to the formal state `formD = Zf`;
* `Tested` is `QUO2a.Tst` (`boxAt` unfolds to `boxS`), so the guard lies in `Km k` by `hSm`.
At `F3g` the inputs are those of `QUZi.zone_passD_F3Bg`: `QUZi.ivmidZ_F3Bg` (`.2.2.2.1`), `QULr.reachAtom_Bg`,
`QUFinP.hSm_Bg`, with `c_p = 833`, `r0 = 0`.  The witness is `QPD7.rowWit_of_base`; `L = 0` is vacuous
(`(clip L B).Nonempty`).  Membership `y ∈ Dr''` is not used.  Generic `par'`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RS

namespace QFTyIAsg

open QLRun
open QPRun QPT1Def QPT1Price QPRLT1

variable {L : ℕ}

section Gen
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}

/-- `AsgTst` is vacuous for `L = 0` (the clipped box `clip L B` lives in `Fin 0`). -/
theorem asgTst_of_L0 (hL0 : ¬ 0 < L) (r : RowKey) (y : coords e → ℝ) :
    QRS5W5.AsgTst F par' γ L e r y := by
  intro k _ c _ _ hB
  obtain ⟨z, -⟩ := hB
  exact absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt) hL0

/-- **`AsgTst` at every point from the witness inputs.**  Generic family: given the agreement of the two
formal runs after the pass on `A k`, the atom reach of `Km k` in `A k` (both at the witness sample, clocks
`k < j + 1`), and the guard inclusion `hSm` (tested births have their guard in `Km k`), the metadata clause
`AsgInM` of the FORMAL pass state holds at every tested birth at every input `y`. -/
theorem asgTst_of_inputs {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    (Km A : ℕ → Finset (Fin L))
    (hSm : ∀ (ω' : Disorder) (k' : ℕ) (S : PP.Iv),
      (I1WRun.boxS F.bp (F.Pr γ ω') 0 L (k' + 1) S).sites ⊆ resBox e → clip L S ⊆ Km k')
    (hagree : ∀ k < j + 1, LocEq (A k)
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k)))
    (hreach : ∀ k < j + 1, QULr.ReachAtom (Km k) (A k)
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k)))
    (y : coords e → ℝ) :
    QRS5W5.AsgTst F par' γ L e r y := by
  intro k hk c hc ht hB
  have hjo : jOf F.par e = j := QUSur.jOf_wit hL hW
  have hk' : k < j + 1 := by omega
  have h0 := QUZx.asgMR_witA hL hW hk' (hagree k hk') (hreach k hk')
  have h1 := QUZx.asgMR_any (par' := par') (r := r) hL (D0 := F.D L)
    (x0 := QPT2Moment.sample (coords e) ω) h0 (F.D L) y
  have hSV : clip L c.2.2 ⊆ Km k := hSm (ofBox e y) k c.2.2 ht.2.2
  have h2 := h1.asg c hc hB hSV
  obtain ⟨e1⟩ := QUSur.rIso_loc (par' := par') (r := r) hL (F.D L) y k
  exact QUZx.asgInM_rIsoP rfl e1 h2

end Gen

/-! ## At `F3g` -/

/-- **S5 leaf A3 at `F3g`** (`QRS5W5.AsgTstStmt`), every `par'`: the inputs of `QUZi.zone_passD_F3Bg`
(`ivmidZ_F3Bg`, `reachAtom_Bg`, `hSm_Bg`, `c_p = 833`, `r0 = 0`) give the metadata assignment clause on the
formal pass state at every tested birth, at every point of every witnessed row. -/
theorem asgTstStmt_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)
    (par' : I1FRun.Params) {γ : ℝ} (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) (L : ℕ) (e : CD.Key) :
    QRS5W5.AsgTstStmt (QXFinal3.F3g Crec P QUConst.qStar) par' γ L e := by
  intro _ _ _ _ hL _ r hne y _
  by_cases hL0 : 0 < L
  · obtain ⟨ω, H, μ, j, hW⟩ := QPD7.rowWit_of_base hne
    refine asgTst_of_inputs hL hW (QUFinP.KmBg Crec P QUConst.qStar 833 0 L e j)
      (QUFinP.KgBg Crec P QUConst.qStar 833 0 L e j)
      (fun ω' => QUFinP.hSm_Bg (Crec := Crec) P QUConst.qStar γ (cp := 833) (r0 := 0) (by norm_num)
        (by norm_num) L e j ω') ?_ ?_ y
    · intro k hk
      exact (QUZi.ivmidZ_F3Bg P QUConst.qStar hγ hW hL0 (cp := 833) (r0 := 0) (by norm_num) (by norm_num)
        (by norm_num)).2.2.2.1 k hk
    · intro k hk
      exact QULr.reachAtom_Bg P QUConst.qStar hγ (cp := 833) (r0 := 0) (by norm_num) hW hk
  · exact asgTst_of_L0 hL0 r.1 y

end QFTyIAsg
