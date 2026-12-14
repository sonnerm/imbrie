import imbrie.QATestsExtend
import imbrie.QATestsLiveWeak
import imbrie.QATestsLiveLoop
import imbrie.QATestsLiveReserve
import imbrie.QATestsLivePending

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open PX PX.PW

variable {L s : ℕ}

variable {X Y : GState L} {Z : Partition L} {P Q : PX.Params} {I S : Finset (Fin L)}
    {T G : Finset (Fin Z.n)} {a b : ℕ}
    {π : I1WPass.Prim X.st} {π' : I1WPass.Prim Y.st} {lng : X.st.ord.idx → Prop}

structure LiveGuard (P Q : PX.Params) (X Y : GState L) (Z : Partition L)
    (π : I1WPass.Prim X.st) (π' : I1WPass.Prim Y.st)
    (I S : Finset (Fin L)) (T G : Finset (Fin Z.n)) (a b s : ℕ) : Prop where
  gate : LiveGate P Q X Y π π' s
  copy : LiveFrontier (P.a X.st.k) X.st Y.st S
  refines : X.st.part.Refines Z
  valid : MarginsValid (Z.meeting I) T G a b
  floor : P.a X.st.k ≤ a
  upper : Q.b Y.st.k ≤ b
  bound : P.b X.st.k ≤ b
  pos : ∀ i, (X.st.atom i).IsPos → (X.st.atom i).book.card ≤ 3*a
  core : ∀ i ∈ Weak.sel P X.st, LiftedOrd X.st Y.st i →
    (X.st.part.rebook Z (X.st.ord.entry i).book ∩ T).Nonempty →
      (X.st.ord.entry i).book ⊆ earlierZone X.st.part Z G

theorem live_principal (h : LiveGuard P Q X Y Z π π' I S T G a b s)
    (z : FC.AccIx P X.st π lng) (hn : LiveShell (X := X.st) z.1.1 z.1.2)
    (hs : X.st.part.phys (Weak.tBook X.st z.1.1 z.1.2) ⊆ S) :
    LiftedOrd X.st Y.st z.1.1 :=
  live_window h.gate.sched h.gate.clock h.copy.ord _
    (QRCLS.short_sub_sel P X.st π lng (QRCLS.accIx_short _ _ _ _ z)) hn.1
    ((X.st.part.phys_mono Finset.subset_union_left).trans hs)

theorem reserve_shell (h : LiveGuard P Q X Y Z π π' I S T G a b s)
    {A : Finset (Fin X.st.part.n)} {d : ℕ}
    (z : FC.AccIx P X.st π lng) (hn : LiveShell (X := X.st) z.1.1 z.1.2)
    (ha : Weak.tBook X.st z.1.1 z.1.2 ⊆ A) (hs : X.st.part.phys A ⊆ S) :
    Reserve X.st.part (FC.cpassC Q Y π' (I1JPass.IsLongF Q Y.st)) I b d A := by
  intro hd
  have hc := live_principal h z hn ((X.st.part.phys_mono ha).trans hs)
  have hsel := QRCLS.short_sub_sel P X.st π lng (QRCLS.accIx_short _ _ _ _ z)
  refine ⟨_,Finset.Subset.trans Finset.subset_union_left ha,(h.gate.roster.st.ordBk z.1.1).1,?_⟩
  intro k hk
  have hupper := (WeakA.mem_selSet_of_mem_sel P hsel).2
  exact available_pass Q Y π' (I1JPass.IsLongF Q Y.st) (h.upper.trans (hd.trans hk))
    (Or.inr (hc k (hupper.le.trans (h.bound.trans (hd.trans hk)))))

theorem live_arm_seed (h : LiveGuard P Q X Y Z π π' I S T G a b s)
    (hp : ReadyAt X Y Z I S T G b) {p : ℕ} {B : Finset (Fin X.st.part.n)}
    (hB : ValidPendingSeed P X I p B) (hb : X.st.part.phys B ⊆ S) :
    Z.meeting I ⊆ X.st.part.rebook Z B ∧ PV.IsIval B ∧ Prepared X.st.part Y Z I T G b p B := by
  rcases hB with ⟨i,-,-,he,hi⟩ | ⟨q,hn,hg,he,hi⟩
  · exact ⟨(congrArg Z.meeting hi).symm.subset,he ▸ (GF.PassAux.base_bk P h.gate.roster.st i).2,
      prepared_origin h.refines h.valid hi⟩
  subst B p
  refine ⟨?_,(h.gate.roster.st.pendBk q).2,(hp q hn hi hb).1⟩
  intro c hc
  obtain ⟨-,x,hx⟩ := Finset.mem_filter.mp hc
  obtain ⟨hxc,hxi⟩ := Finset.mem_inter.mp hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,Finset.mem_inter.mpr
    ⟨hxc,h.gate.roster.p2.sub q (hi.symm.subset hxi)⟩⟩

theorem live_word (h : LiveGuard P Q X Y Z π π' I S T G a b s)
    (hp : ReadyAt X Y Z I S T G b) {d : ℕ} {A : Finset (Fin X.st.part.n)}
    (hd : ValidDecomp P X π lng d I (X.st.part.phys A)) (hs : X.st.part.phys A ⊆ S) :
    Ready X.st.part (FC.cpassC Q Y π' (I1JPass.IsLongF Q Y.st)) Z I T G b d A := by
  obtain ⟨p,B,hB,m,f,hm,hact,hret,hprice,he⟩ := hd
  let U := fun j => Weak.tBook X.st (f j).1.1 (f j).1.2
  let c := fun j => Weak.tGrade P X.st (f j).1.1 (f j).1.2
  have heq : B ∪ Finset.univ.biUnion U = A := by
    have hu := congrArg X.st.part.meeting he
    rwa [meeting_phys,meeting_phys] at hu
  have hsub (j : Fin m) : X.st.part.phys (U j) ⊆ S :=
    (X.st.part.phys_mono ((Finset.subset_biUnion_of_mem U (Finset.mem_univ j)).trans
      (Finset.subset_union_right.trans heq.subset))).trans hs
  obtain ⟨hi,hb,hpr⟩ := live_arm_seed h hp hB
    ((X.st.part.phys_mono (Finset.subset_union_left.trans heq.subset)).trans hs)
  constructor
  case right =>
    let j : Fin m := ⟨0,hm⟩
    exact reserve_shell h (f j) (hact j)
      ((Finset.subset_biUnion_of_mem U (Finset.mem_univ j)).trans
        (Finset.subset_union_right.trans heq.subset)) hs
  rw [←heq,←hprice]
  rcases hpr with ⟨hbp,hav⟩ | ha
  · refine Or.inl ⟨hbp.trans (Nat.le_add_right _ _),?_⟩
    intro l hl
    exact extend_word (U := U) (c := c) Y π' (fun hi => h.gate.short _ hi) hav hm hret
      (fun i => (live_shell h.gate h.copy (f i) (hact i) (hsub i)).1) hl
  refine Or.inr (live_loop h.gate.roster.st h.gate.sched.1 h.refines h.valid h.floor
    hi hb h.gate.short h.upper h.pos h.copy.pad f hret hact ?_ ha)
  intro i
  have hf := live_shell h.gate h.copy (f i) (hact i) (hsub i)
  exact ⟨hsub i,hf.1,hf.2,h.core _ (QRCLS.short_sub_sel P X.st π lng
    (QRCLS.accIx_short _ _ _ _ (f i))) (live_principal h (f i) (hact i) (hsub i))⟩

end QATests
