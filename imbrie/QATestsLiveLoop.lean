import imbrie.QATestsArmAdvance
import imbrie.QATestsArmChain
import imbrie.QATestsArmRadius
import imbrie.QATestsArmTip
import imbrie.QATestsGrowing
import imbrie.QATestsLivePrim
import imbrie.QATestsLiveStart

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical

namespace QATests

open PX PX.PW

variable {L : ℕ}

variable {X Y : GState L} {P Q : PX.Params} {Z : Partition L}
    {I T G : Finset (Fin Z.n)} {a b p m w : ℕ}
    {π : I1WPass.Prim X.st} {lng : X.st.ord.idx → Prop} {π' : I1WPass.Prim Y.st}
    {B : Finset (Fin X.st.part.n)} {S : Finset (Fin L)}

theorem live_loop (hX : GF.RosterSt P X.st) (h3 : P.s = 3)
    (h : X.st.part.Refines Z) (hv : MarginsValid I T G a b) (hw : w ≤ a)
    (hbi : I ⊆ X.st.part.rebook Z B) (hb : PV.IsIval B)
    (hshort : ∀ i ∈ Weak.sel Q Y.st, i ∈ FC.short Q Y.st π' (I1JPass.IsLongF Q Y.st))
    (hbd : Q.b Y.st.k ≤ b)
    (hpos : ∀ i, (X.st.atom i).IsPos → (X.st.atom i).book.card ≤ 3*a)
    (hpad : LivePads X.st Y.st w S)
    (f : Fin m → FC.AccIx P X.st π lng) (hret : FC.RetK P X.st π lng B f)
    (hact : ∀ j, LiveShell (X := X.st) (f j).1.1 (f j).1.2)
    (hpaid : ∀ j,
      let U := Weak.tBook X.st (f j).1.1 (f j).1.2
      let c := Weak.tGrade P X.st (f j).1.1 (f j).1.2
      let K := (X.st.ord.entry (f j).1.1).book
      X.st.part.phys U ⊆ S ∧
      Gen Q X.st.part Y π' U c ∧ Start Q X.st.part Y π' U (c + (w-1)) ∧
      ((X.st.part.rebook Z K ∩ T).Nonempty → K ⊆ earlierZone X.st.part Z G))
    (hseed : GuardBalance X.st.part Z (fun K q => Lifted X.st.part Y.st q K) I T G b B p) :
    let A := B ∪ Finset.univ.biUnion (fun j => Weak.tBook X.st (f j).1.1 (f j).1.2)
    let d := p + ∑ j, Weak.tGrade P X.st (f j).1.1 (f j).1.2
    let W := FC.cpassC Q Y π' (I1JPass.IsLongF Q Y.st)
    GuardBalance X.st.part Z (fun K q => Lifted X.st.part W.st q K) I T G b A d := by
  intro A d W
  have hs : GuardBalance X.st.part Z (Growing Q X.st.part Y π') I T G b B p :=
    balance_map hseed (fun _ _ _ _ hl => growing_start hshort (Or.inl hl))
  let U := fun j => Weak.tBook X.st (f j).1.1 (f j).1.2
  let c := fun j => Weak.tGrade P X.st (f j).1.1 (f j).1.2
  have hu (j : Fin m) : PV.IsIval (U j) := (GF.PassAux.tBook_bk P hX π lng (f j)).2
  refine balance_map (balance_chain (U := U) (c := c) hs hb hu hret ?_)
    (fun _ _ _ hk hg => growing_close hg (hbd.trans hk))
  intro j A' d' hba ha ho h'
  obtain ⟨hsub,hgen,hst,hcore⟩ := hpaid j
  have hsh := (GF.PassAux.acc_mem P π lng (f j)).2
  have hc : (U j).card ≤ 3*c j := by
    rw [← h3]
    exact GF.PassAux.tBook_card P hX _ hsh
  have hk := (X.st.part.rebook_isBooking (Q := Z) (hX.ordBk (f j).1.1)).2
  have hvb : a ≤ b := hv.2.2.2.2.2.2.2.2
  refine arm_advance h hv (hbi.trans (X.st.part.rebook_mono Z hba)) ha (hu j) ho hc hk
    (distance_projected hX h hsh hpos) hcore ?_
    (growing_mono (growing_start hshort hst) (by
      exact (Nat.add_le_add_left (Nat.sub_le _ _ |>.trans hw) _).trans (le_max_right _ _)))
    (fun _ _ _ hg hmeet => growing_extend hg hgen hmeet) h'
  intro E he hne hkg
  refine exposed_connector (R := fun K => Growing Q X.st.part Y π' K b)
    hX hsh he hne hkg ?_
  intro z hz
  have hconn := I1MSupp.conn_meets (hX.ordBk (f j).1.1) (PX.conns_mem hsh hz)
  have hz' : X.st.part.phys (X.st.atom z).book ⊆ S := by
    refine (X.st.part.phys_mono ?_).trans hsub
    intro x hx
    exact Finset.mem_union_right _ ((I1MSupp.mem_foldr_union _ x (f j).1.2.conns).mpr ⟨z,hz,hx⟩)
  intro m' A'' c' d''
  exact growing_start hshort (Or.inl (fun l hl => hpad z hconn.1 ((hact j).2 z hz) hz' l (hw.trans (hvb.trans hl)))) A'' c' d''

end QATests
