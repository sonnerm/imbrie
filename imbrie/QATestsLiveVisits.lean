import imbrie.QATestsLivePrefix
import imbrie.I1ZDefs
import imbrie.I1YSkel
import imbrie.QUSupDec
import imbrie.QUSupStart

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open ImbrieModel PX PX.SB PX.FC
open Birth.Geometry (Ival)
open Birth.Stage (Numerics)
open I1ZDefs I1YSkel QUSup

variable {L : ℕ} {μ : ℤ → Bool}

section
variable (P : PX.Params) (n : Numerics) (m : ℤ → Bool) (ν : Disorder) (L : ℕ)

theorem clean_ordinary (i : OrdIdxR (sOutYm P m 0 L))
    (hd : 2 ≤ (ordRT _ i).deg) (hn : (ordTermYm P n m ν 0 L i).value ≠ 0) :
    VisOff (L := L) ν 0 (ordRT _ i).visit := by
  have hr := clean_run (L := L) ν 0 P.χ n m P.γ
  have run : RunQ (CleanTerm ν 0) (CleanTerm ν 0) (outYm P n m ν 0 L) (sOutYm P m 0 L) :=
    run_Q hr (K P) (K P)
  have hi : HoldsF (CleanTerm ν 0) (ordIsoYm P n m ν 0 L) :=
    holds_add (holds_ofList run.reg) (tailIso_holds hr.br hr.sc _ _ run.tail)
  obtain ⟨he,he'⟩ := ord_metaYm P n m ν 0 L i
  rw [he] at hd
  rw [he']
  exact (hi.symm i.1).2 hd (fun h => hn (value_of_row_zero h))

theorem clean_pending (q : PendIdxR (sOrigsYm P m 0 L))
    (hd : 2 ≤ (pendRT _ q).deg) (hn : (pendTermYm P n m ν 0 L q).value ≠ 0) :
    VisOff (L := L) ν 0 (pendRT _ q).visit := by
  have hr := clean_run (L := L) ν 0 P.χ n m P.γ
  have hp := clean_pend (L := L) ν 0 P.χ n m P.γ
  have hi : CleanTerm ν 0 (pendTermYm P n m ν 0 L q) (pendRT _ q) :=
    (((prun_Q hr hp (K P) (K P)).get _ (origIdxYm P n m ν 0 L q.1)).2).symm q.2.1
  obtain ⟨he,he'⟩ := pend_metaYm P n m ν 0 L q
  rw [he] at hd
  rw [he']
  exact hi.2 hd (fun h => hn (value_of_row_zero h))

theorem clean_positive (i : PosIdxR (sOutYm P m 0 L))
    (hn : (posTermYm P n m ν 0 L i).value ≠ 0) :
    VisOff (L := L) ν 0 (posRT _ i).visit := by
  rw [(pos_metaYm P n m ν 0 L i).2]
  exact ((pos_dec P n m ν 0 L i).resolve_left hn).1

end

/-- For a nonzero term, only sites with a nonzero field or an incident
nonzero bond need be compared between the two masks. The one-site
buffer of such a visited site must fit in the booking. -/
def CoupledAgreement (ν : Disorder) (m μ : ℤ → Bool) (S : Finset (Fin L)) : Prop :=
  ∀ x ∈ S, buf (Ival.point x.val) ⊆ S → m x.val = true → ¬ Dec ν 0 x → μ x.val = true

theorem compatible_visit {ν : Disorder} {m : ℤ → Bool} {V : Ival} {S : Finset (Fin L)}
    (hm : CoupledAgreement ν m μ S) (hs : buf V ⊆ S) (hv : VisOff (L := L) ν 0 V) :
    ∀ x : Fin L, V.lo ≤ x.val → (x.val:ℤ) ≤ V.hi → m x.val = true → μ x.val = true := by
  intro x hlo hhi hh
  exact hm x (hs ((SB.w_mem_buf _ _).mpr ⟨by omega,by omega⟩))
    ((SB.sbhp_buf_mono (I := Ival.point x.val) (J := V) ⟨hlo,by rw [QULa.point_hi]; exact hhi⟩).trans hs)
    hh (hv x ⟨hlo,hhi⟩)

end QATests
