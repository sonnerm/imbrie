import imbrie.QAPairPending
import imbrie.QAPairTail
import imbrie.QUJetPref

/-! # Aligned two-point bounds for the positive, ordinary and pending families -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.FC
open ImbrieModel.Birth.Stage (Numerics)

namespace QAPair
variable (P : PX.Params) (n : Numerics) (o : ℤ) (L : ℕ)
    (A : Move (QUJetPref.setup P n o))

theorem pos (i : I1ZDefs.PosIdxR (sOutYm P A.mask o L)) :
    Reg A 1 (fun x => posTermYm P n A.mask x o L i) (I1ZDefs.posRT _ i) := by
  have hr := run A (SB.K P) (L := L) (SB.K P)
  have hg := hr.diag.get i.1.val (i.1.2)
  have e : ∀ x, posTermYm P n A.mask x o L i =
      ((Prefix.run P.χ n (SB.K P) A.mask P.γ x o L (SB.K P)).diagonal).getD i.1.val (QPMRStart.dT false) :=
    fun x => QPMRStart.getD_eq (Prefix.run P.χ n (SB.K P) A.mask P.γ x o L (SB.K P)).diagonal _
  simp only [e]
  exact hg

theorem ord (i : I1ZDefs.OrdIdxR (sOutYm P A.mask o L)) :
    Reg A 1 (fun x => ordTermYm P n A.mask x o L i) (I1ZDefs.ordRT _ i) := by
  have hr := run A (SB.K P) (L := L) (SB.K P)
  obtain ⟨j, hj⟩ := i
  rcases j with p | j
  · have hg := hr.reg.get p.val (p.2)
    have e : ∀ x, ordTermYm P n A.mask x o L ⟨Sum.inl p, hj⟩ =
        ((Prefix.run P.χ n (SB.K P) A.mask P.γ x o L (SB.K P)).regular).getD p.val (QPMRStart.dT false) :=
      fun x => (QPMRStart.ev_add_inl _ _ p).trans (QPMRStart.ev_ofList _ p)
    simp only [e]
    exact hg
  · exact tail A (SB.K P) (SB.K P) j

theorem pend (q : I1ZDefs.PendIdxR (sOrigsYm P A.mask o L)) :
    Reg A 98 (fun x => pendTermYm P n A.mask x o L q) (I1ZDefs.pendRT _ q) := by
  obtain ⟨r, j, hj⟩ := q
  have hl := els_lookup (origins A (SB.K P) (L := L) (SB.K P)) r.val r.2 j
  have e : ∀ x, pendTermYm P n A.mask x o L ⟨r, j, hj⟩ =
      QPMRStart.lookup (QPMRStart.OLev (I1YSkel.prunOLY P.χ n (SB.K P) A.mask P.γ x o L (SB.K P))) r.val
        ((sOrigsYm P A.mask o L).get r) j :=
    fun x => QPMRStart.lookup_get (I1YSkel.prunOLY P.χ n (SB.K P) A.mask P.γ x o L (SB.K P)) (origIdxYm P n A.mask x o L r) j
  simp only [e]
  exact hl

end QAPair
