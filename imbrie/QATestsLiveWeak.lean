import imbrie.QATestsLiveGen
import imbrie.QATestsLiveOrd

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open PX PX.PW

variable {L s : ℕ}

variable {X Y : GState L} {P Q : PX.Params}
    {π : I1WPass.Prim X.st} {π' : I1WPass.Prim Y.st} {lng : X.st.ord.idx → Prop}
    {S : Finset (Fin L)}

structure LiveGate (P Q : PX.Params) (X Y : GState L) (π : I1WPass.Prim X.st)
    (π' : I1WPass.Prim Y.st) (s : ℕ) : Prop where
  valid : P.Valid
  valid' : Q.Valid
  sched : Schedule P
  sched' : Schedule Q
  clock : X.st.k = s+1
  same : Y.st.k = X.st.k
  refines : X.st.part.Refines Y.st.part
  finite : Y.st.GradedFinite
  short : ∀ i ∈ Weak.sel Q Y.st, i ∈ FC.short Q Y.st π' (I1JPass.IsLongF Q Y.st)
  acc : ∀ i ∈ Weak.sel Q Y.st, ∀ t ∈ Weak.shells Y.st i, t ∈ Weak.acc Q Y.st i
  roster : GF.Roster P X
  roster' : GF.RosterSt Q Y.st
  prim : LivePrim P X.st π
  beyond : ∀ i ∉ Weak.sel P X.st, P.b X.st.k ≤ (X.st.ord.entry i).grade

theorem live_shell (h : LiveGate P Q X Y π π' s)
    (hf : LiveFrontier (P.a X.st.k) X.st Y.st S)
    (z : FC.AccIx P X.st π lng)
    (hn : LiveShell (X := X.st) z.1.1 z.1.2)
    (hs : X.st.part.phys (Weak.tBook X.st z.1.1 z.1.2) ⊆ S) :
    Gen Q X.st.part Y π' (Weak.tBook X.st z.1.1 z.1.2) (Weak.tGrade P X.st z.1.1 z.1.2) ∧
    Start Q X.st.part Y π' (Weak.tBook X.st z.1.1 z.1.2)
      (Weak.tGrade P X.st z.1.1 z.1.2 + (P.a X.st.k-1)) := by
  obtain ⟨hsh,ha⟩ := GF.PassAux.acc_mem P π lng z
  have ha' : z.1.2 ∈ Weak.acc P X.st z.1.1 := by
    obtain ⟨⟨i,a⟩,h⟩ := z
    obtain ⟨i',-,ha⟩ := Finset.mem_biUnion.mp h
    obtain ⟨a',ha',he⟩ := Finset.mem_image.mp ha
    cases he
    exact ha'
  exact live_gen h.valid h.sched h.sched' h.valid' h.clock h.same h.refines h.finite
    (fun hi => h.short _ hi) (fun hi _ hb => h.acc _ hi _ hb) h.roster.st h.roster'
    (live_window h.sched h.clock hf.ord) hf.pos hf.pad (QRCLS.short_sub_sel _ _ _ _ hsh) ha' hn hs

theorem live_pass (h : LiveGate P Q X Y π π' s)
    (hf : LiveFrontier (P.a X.st.k) X.st Y.st S) (lng : X.st.ord.idx → Prop) :
    LiveFrontier (P.b X.st.k) (FC.cpassC P X π lng).st
      (FC.cpassC Q Y π' (I1JPass.IsLongF Q Y.st)).st S := by
  have hab : Q.a Y.st.k = P.a X.st.k := by rw [h.same,h.sched.2.2.1,h.sched'.2.2.1]
  have hbb : Q.b Y.st.k = P.b X.st.k := by rw [PX.Params.b,PX.Params.b,h.same,h.sched.2.2.1,h.sched'.2.2.1]
  have hsel (i : Y.st.ord.idx) (hl : Q.a Y.st.k ≤ (Y.st.ord.entry i).grade)
      (hu : (Y.st.ord.entry i).grade < Q.b Y.st.k) :
      i ∈ FC.short Q Y.st π' (I1JPass.IsLongF Q Y.st) := by
    apply h.short
    rw [WeakA.mem_sel_iff Q h.finite,Weak.selSet,Set.mem_ofPred_eq]
    exact ⟨hl,hu⟩
  have ho := live_window h.sched h.clock hf.ord
  refine ⟨?_,live_copies_pass P Q X Y π π' lng _ hf.pos ho h.prim ?_,
    live_pads_pass P Q X Y π π' lng _ hf.pad ho (h.valid.a_mono (Nat.lt_succ_self _)).le h.prim hbb⟩
  · rw [←hbb]
    exact live_pass_ord (X := X) (Y := Y) h.prim h.valid' hsel h.short (hab.symm ▸ hf.ord)
      (fun _ hi => hbb.trans_le (h.beyond _ hi)) (fun z hn hs => (live_shell h hf z hn hs).1)
  intro i hi k hg
  obtain ⟨hl,hu⟩ := WeakA.mem_selSet_of_mem_sel P hi
  exact hsel k (hab.trans_le (hl.trans_eq hg.symm)) (hg.trans_lt (hu.trans_eq hbb.symm))

end QATests
