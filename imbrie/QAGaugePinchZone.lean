import imbrie.QAGaugePinch
import imbrie.QAGaugeOrigin

/-! # Removing exterior positive terms from the cost of an interior birth

The zone estimate confines the whole birth to its guard. Intersecting
this support with the original promotion support removes all exterior
spill, even after rebooking.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS
namespace QAGauge.Track
variable {L : ℕ} {Z Z' : GState L} {P P' : Params} {bs : List QUO2aRun.Trip} {V G : Finset (Fin L)}
  {τ : I1OpStep.TIx L bs} {i : Z.st.aIdx}

structure Narrow (P : Params) (Z : GState L) (bs : List QUO2aRun.Trip) (V : Finset (Fin L)) : Prop where
  zone : QUSv.ZInv V Z.st
  asg : QULh.AsgMR P Z bs V
  orig : Original V Z
  herm : I1WHerm.HermSt Z.st

theorem Narrow.original (h : Narrow P Z bs V) (hs : clip L (I1VCompose.tS τ) ⊆ V)
    (hi : AsgAtom Z (I1OpStep.tB τ) i) {p s α I} (hk : (Z.st.atom i).kind = .pos p s α I) :
    MFI.SupportedOn I (Z.st.atom i).op := by
  have ha := (h.asg.asg _ (List.get_mem _ _) τ.2 hs).atom i hi
  have hb := Finset.subset_union_left.trans (ha.trans hs)
  intro j hj m
  by_cases hv : j ∈ V
  · exact h.orig i p s α I hk j
      (fun he => (Finset.mem_union.1 he).elim hj (fun hc => Finset.mem_compl.1 hc hv)) m
  · exact h.zone.atomIn i hb j (fun he => hv (hb he)) m

theorem silent (E : I1RLDefs.LocIso (QUNear.UL L) Z Z') (h : Narrow P Z bs V) (h' : Narrow P' Z' bs V)
    (hs : clip L (I1VCompose.tS τ) ⊆ V) (hi : AsgAtom Z (I1OpStep.tB τ) i) (hp : (Z.st.atom i).IsPos)
    (hd : Disjoint (I1RLDefs.kindSupp (Z.st.atom i).kind) G) :
    BlockCost G (Z.st.atom i).op (Z'.st.atom (QUNear.eaU E i)).op 0 0 := by
  obtain ⟨p,s,α,I,hk⟩ := hp
  have hk' : (Z'.st.atom (QUNear.eaU E i)).kind = .pos p s α I := by
    have he : I1ZDefs.eraseρ (Z'.st.atom (QUNear.eaU E i)).kind = I1ZDefs.eraseρ (Z.st.atom i).kind :=
      E.ea_kind ⟨i,Finset.subset_univ _⟩
    rw [hk] at he
    cases he' : (Z'.st.atom (QUNear.eaU E i)).kind <;> rw [he'] at he <;> simp [I1ZDefs.eraseρ] at he ⊢
    exact he
  rw [hk,I1RLDefs.kindSupp] at hd
  have hg : I ⊆ Gᶜ := fun j hj => Finset.mem_compl.2
    (Finset.disjoint_left.1 hd (Finset.mem_insert_of_mem hj))
  have hx := (h.original hs hi hk).mono hg
  have hy := (h'.original hs ((QUNear.asgAtom_eaU E _ _).2 hi) hk').mono hg
  exact BlockCost.exterior (fun j hj m => (hy j hj m).sub_right (hx j hj m))
    (Matrix.IsHermitian.sub (h'.herm.atom _) (h.herm.atom _))

end QAGauge.Track
