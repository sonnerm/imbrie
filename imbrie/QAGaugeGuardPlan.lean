import imbrie.QAGaugeMark
import imbrie.QAGaugeTrackRow

/-! # Choosing birth tables for the residual estimate

A birth can receive a marked field if its core is affected, its guard
lies in the current zone, and it stays separate from the distinguished
core. Up to the distinguished birth we impose the last condition on
the whole guard so that reserved bare terms stay out of the estimate.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX PX.PW PX.RS
namespace QAGauge.Track

variable {L : ℕ} {Z : GState L} {F R : PP.Reg} {G U V : Finset (Fin L)} {o : QPBXTCCertP.OwnW} {j : ℕ}
  {P : Params} {bs : List QUO2aRun.Trip} {a : Track Z}

def Before (o : QPBXTCCertP.OwnW) (j : ℕ) : Prop := ∃ b, o = .core b ∧ j ≤ b.k

def Crossing (L : ℕ) (o : QPBXTCCertP.OwnW) (j : ℕ) (bs : List QUO2aRun.Trip) : Prop :=
  Before o j → ¬ Before o (j+1) → (ownCore L o).Nonempty →
    ∃ τ : I1OpStep.TIx L bs, clip L (I1OpStep.tB τ) = ownCore L o

def Eligible (G V : Finset (Fin L)) (o : QPBXTCCertP.OwnW) (j : ℕ) (B S : Finset (Fin L)) :=
  ¬ Disjoint S V ∧ B ⊆ G ∧ Disjoint B (ownCore L o) ∧ (Before o j → Disjoint S (ownCore L o))

def chooseAt (G V : Finset (Fin L)) (o : QPBXTCCertP.OwnW) (j : ℕ) {bs : List QUO2aRun.Trip} (τ : I1OpStep.TIx L bs) :=
  clip L (I1VCompose.tS τ) ⊆ V ∧ clip L (I1OpStep.tB τ) ⊆ G ∧ Disjoint (clip L (I1OpStep.tB τ)) (ownCore L o) ∧
    (Before o j → Disjoint (clip L (I1VCompose.tS τ)) (ownCore L o))

structure PlanInv (G V : Finset (Fin L)) (o : QPBXTCCertP.OwnW) (j : ℕ) (a : Track Z) (F : PP.Reg) : Prop where
  reads : ∀ i, Reads (Z.st.part.phys (Z.st.atom i).book) (a.piece i) ∧ Reads (outside G o) (a.piece i)
  bare : ∀ i src, (Z.st.atom i).kind = .bare src →
    bareSites src ⊆ Z.st.part.phys (Z.st.atom i).book ∧ (a.pick i ↔ Disjoint (bareSites src) (ownCore L o)) ∧
    (¬ Before o j → a.pick i)
  table : ∀ i K r, (Z.st.atom i).kind = .table K r →
    K.Nonempty ∧ (a.pick i → Disjoint K (ownCore L o)) ∧
      ∃ Pc ∈ F.cores, clip L Pc.iv = K ∧ (Eligible G V o j K (clip L Pc.guard) → a.pick i)

theorem PlanInv.pass (h : PlanInv G U o j a F) (hv : V ⊆ U) (P : Params)
    (π : I1WPass.Prim Z.st) (lng : Z.st.ord.idx → Prop) :
    PlanInv G V o j (a.pass (P := P) π lng) F := by
  refine ⟨?_,?_,?_⟩
  · rintro (i|q)
    · exact h.reads i
    · simp [piece,Track.pass,Reads]
  · rintro (i|q) src hk
    · exact h.bare i src hk
    · change AtomKind.pos _ _ _ _ = _ at hk
      cases hk
  · rintro (i|q) K r hk
    · obtain ⟨hne,hp,Pc,hc,he,ht⟩ := h.table i K r hk
      refine ⟨hne,hp,Pc,hc,he,fun he => ht ⟨?_,he.2⟩⟩
      exact fun hd => he.1 (hd.mono_right hv)
    · change AtomKind.pos _ _ _ _ = _ at hk
      cases hk

theorem PlanInv.start {ρ : QPFRow.FormalRow} (x y : ρ.κ → ℝ) (Q : Finset ℤ) (u v : QPT2Cat.crd Q → ℝ)
    (G V : Finset (Fin ρ.L)) (o : QPBXTCCertP.OwnW) :
    PlanInv G V o 0 (atStart ((pair ρ x y).rA 0).Y G o u v) ((pair ρ x y).rA 0).F := by
  let Z := ((pair ρ x y).rA 0).Y
  have hsites : ∀ i src, (Z.st.atom i).kind = .bare src → bareSites src ⊆ Z.st.part.phys (Z.st.atom i).book := by
    rintro (b|i) src hs
    · change AtomKind.bare b = _ at hs
      cases hs
      exact Partition.subset_phys_meeting (PX.Partition.single ρ.L) (bareSites b)
    · change AtomKind.pos _ _ _ _ = _ at hs
      cases hs
  refine ⟨?_,?_,?_⟩
  · intro i
    by_cases hp : (atStart Z G o u v).pick i
    · obtain ⟨src,hs,_⟩ := hp
      have h := atStart_reads (G := G) (o := o) (x := u) (y := v) (Z := Z) (i := i) hs
      exact ⟨h.1.mono (hsites i src hs),h.2⟩
    · unfold piece
      rw [ite_eq_right hp]
      exact ⟨Reads.zero _,Reads.zero _⟩
  · intro i src hs
    refine ⟨hsites i src hs,atStart_pick hs,fun hb => (atStart_pick hs).2 ?_⟩
    cases o with
    | core b => exact (hb ⟨b,rfl,Nat.zero_le _⟩).elim
    | free s => exact disjoint_bot_right
  · rintro (b|i) K r hs
    · change AtomKind.bare b = _ at hs
      cases hs
    · change AtomKind.pos _ _ _ _ = _ at hs
      cases hs

end QAGauge.Track
