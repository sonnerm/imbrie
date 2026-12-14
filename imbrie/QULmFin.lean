import imbrie.QULmCtx
import imbrie.QULbF0
import imbrie.QXFinal3
import imbrie.I1RLDefs

/-! # QULmFin · the Type I pair `prin ∧ gate` from the positive-volume residuals (worker QULm)

Round of 2026-12-07 20:00 (extra worker), item 3. Log: `QU_LM_log.md`.

The final assembly (`QUFinR`) keeps Type I as ONE field of type
`∀ γ, (F3 P q).InRange γ → QPRLK.PrinLocT1'' (F3 P q) q.par1 γ ∧ QPRLVGate.GateLocT1 (F3 P q) q.par1 γ`.
These lemmas give exactly that field from each positive-volume residual, weakest first:

* `t1_of_T1LocWRc` (`T1RunsWRp ∧ PrinRestpC ∧ GateMarginp`: no `bvol`, clipped-box context; any families);
* `t1_of_DRc` (QULd's families at `F3`: only `T1RunsDRp` and `PrinRestDpC`; margin, nesting, `margin`
  field, clock-0 `iv`, ghost births all proved);
* `f0_KmTF`: QULa's F0 at the FORMAL clock-0 state (the `gs'` of RLV's step that
  `QULa.not_hst_rlv_of_wit` refutes for the unrepaired `QPRLV2.StepSt2`) against QULd's value boxes: the
  repaired `GuardSepR` (`QULb.StepSt2R`) does not ask the failing assignment there (formal twin of
  `QULmNot.f0_KmT`, from QULb's `f0_sepF`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QXFinal3

namespace QULm

/-- **The Type I pair from `T1LocWRc`.** -/
theorem t1_of_T1LocWRc (P : DisorderLaw) (q : Par)
    (h : ∀ γ, (F3 P q).InRange γ → T1LocWRc (F3 P q) q.par1 γ) :
    ∀ γ, (F3 P q).InRange γ →
      QPRLK.PrinLocT1'' (F3 P q) q.par1 γ ∧ QPRLVGate.GateLocT1 (F3 P q) q.par1 γ :=
  fun γ hγ => ⟨prin_F3c P q h γ hγ, gate_F3c P q h γ hγ⟩

/-- **The Type I pair at QULd's families** from the run fields `T1RunsDRp` and the principal's
non-box fields `PrinRestDpC` alone (`617 ≤ c_p` is not needed here; `c_p ≤ 4000`, `r0 + D0 ≤ 481`). -/
theorem t1_of_DRc (P : DisorderLaw) (q : Par) {cp r0 D0 : ℕ} (hcp : cp ≤ 4000) (hr0 : r0 + D0 ≤ 481)
    (hT : ∀ γ, (F3 P q).InRange γ → T1RunsDRp (F3 P q) q.par1 γ r0 (QULd.pF cp))
    (hR : ∀ γ, (F3 P q).InRange γ → PrinRestDpC (F3 P q) q.par1 γ D0) :
    ∀ γ, (F3 P q).InRange γ →
      QPRLK.PrinLocT1'' (F3 P q) q.par1 γ ∧ QPRLVGate.GateLocT1 (F3 P q) q.par1 γ :=
  t1_of_T1LocWRc P q (fun γ hγ => t1LocWRc_F3 P q γ hcp hr0 (hT γ hγ) (hR γ hγ))

section F0
open PX.RS I1RLDefs

/-- **F0 (QULa) at the formal clock-0 state, against QULd's value boxes** (`QULb.f0_sepF`, `f0_row`,
`QULd.KmT_sub_clip`): the assignment inside the guard fails, the guard does not lie inside `KmT … k`,
and the failing atom satisfies `GuardSepR.out` there. -/
theorem f0_KmTF {L : ℕ} (P P' : Params) {P0 : Params} {n : Birth.Stage.Numerics} {μ : ℤ → Bool}
    {ω0 : Disorder} {plus : Config L} (hK : 2 ≤ PX.SB.K P0) {e : CD.Key} (hlh : CD.lo e + 1 ≤ CD.hi e)
    {x : Fin L} (hxe : (x.val : ℤ) = CD.lo e) (hx : μ (0 + (x.val : ℤ)) = true) (hx1 : 1 ≤ x.val)
    (hxL : x.val + 1 < L) {C B S : PP.Iv} (hB1 : B.lo ≤ (x.val : ℤ) + 1) (hB2 : (x.val : ℤ) + 1 ≤ B.hi)
    (hBS : B.Sub S) (hS : S.lo = (x.val : ℤ)) (r0 : ℕ) (p g : ℕ → ℕ) (j k : ℕ) :
    ¬ QPGLoc.AsgIn P' (clip L S) (I1JPass.gpassF P (FC.fstartY P0 n μ ω0 0 L plus)) C B ∧
      ¬ clip L S ⊆ QULd.KmT r0 p g L e j k ∧
      ∃ a, AsgAtom (I1JPass.gpassF P (FC.fstartY P0 n μ ω0 0 L plus)) B a ∧
        aSupp (I1JPass.gpassF P (FC.fstartY P0 n μ ω0 0 L plus)) a ⊆
          clip L S ∪ (QULd.KmT r0 p g L e j k)ᶜ :=
  QULb.f0_sepF P P' hK hx hx1 hxL hB1 hB2 hBS hS
    (QULb.f0_row hlh hxe (QULd.KmT_sub_clip r0 p g L e j k)).1
    (QULb.f0_row hlh hxe (QULd.KmT_sub_clip r0 p g L e j k)).2

end F0

end QULm

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QULm
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem t1_of_T1LocWRcg (P : DisorderLaw) (q : Par)
    (h : ∀ γ, (F3g Crec P q).InRange γ → T1LocWRc (F3g Crec P q) q.par1 γ) :
    ∀ γ, (F3g Crec P q).InRange γ →
      QPRLK.PrinLocT1'' (F3g Crec P q) q.par1 γ ∧ QPRLVGate.GateLocT1 (F3g Crec P q) q.par1 γ :=
  fun γ hγ => ⟨prin_F3cg P q h γ hγ, gate_F3cg P q h γ hγ⟩

end QULm
