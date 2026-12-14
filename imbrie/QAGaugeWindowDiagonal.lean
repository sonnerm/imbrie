import imbrie.QAGaugeWindowTight

/-! # Local access from a diagonal zone

The pass uses its full margin only for atoms that touch the layer.
This applies equally to shifted providers under localized support
and diagonal hypotheses.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX PX.PW

namespace QAGauge

variable {L : ℕ} {Y : GState L} {P : Params} {i : Y.st.ord.idx} {F : PP.Reg}
  {Z : Finset (Fin L)}

theorem localRead_zc (hs : QUSv.ZInv Z Y.st) (hd : QUZ.DiagZ Z Y.st)
    (hj5 : QUZ.J5Z Z Y.st) (htab : ∀ j, (Y.st.atom j).IsTable → ∃ c, (Y.st.atom j).book = {c})
    (ht : Tight Y)
    (hh : I1WHerm.HermSt Y.st) (hb : I1RPShell.Book Y)
    (hi : Y.st.part.phys (Y.st.ord.entry i).book ⊆ Z)
    (ha : ∀ j ∈ touching Y i, Y.st.part.phys (Y.st.atom j).book ⊆ Z) :
    LocalRead Y i := by
  refine ⟨hb.ord i,hs.ordIn _ hi,hh.ord i,fun j hj => hs.atomIn _ (ha j hj),?_⟩
  intro j hj hp hn
  cases hk : (Y.st.atom j).kind with
  | bare src =>
    refine I1MSupp.EC_of_comm (hd j (ha j hj)) (hj5.ord j src i hk hi ?_)
    intro hsite
    apply hn
    rw [ht _ _ hk]
    exact ShellA.meeting_sub hsite
  | pos p y α I => exact (hp ⟨p,y,α,I,hk⟩).elim
  | table K r =>
    obtain ⟨c,hc⟩ := htab j ⟨K,r,hk⟩
    have hd : Disjoint (Y.st.atom j).book (Y.st.ord.entry i).book := by
      rw [hc,Finset.disjoint_singleton_left]
      intro hmem
      exact hn (hc ▸ Finset.singleton_subset_iff.2 hmem)
    exact I1MSupp.EC_of_disj (hs.ordIn i hi) (hs.atomIn j (ha j hj)) (ShellA.disjoint_phys hd)

theorem touching_inside {V : Finset (Fin L)} {D : ℕ} (hd : QLPass.AllDiam D Y)
    (hreach : ∀ x ∈ V, ∀ z : Fin L, z.val ≤ x.val + D → x.val ≤ z.val + D → z ∈ Z)
    (hv : layerSites Y.st i ⊆ V) (j : Y.st.aIdx) (hj : j ∈ touching Y i) :
    I1RLDefs.aSupp Y j ⊆ Z := by
  obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.1 (Finset.mem_filter.1 hj).2
  have hx' : x ∈ I1RLDefs.aSupp Y j := Finset.mem_union_left _ hy
  intro z hz
  exact hreach x (hv hx) z (hd j x hx' z hz) (hd j z hz x hx')

end QAGauge
