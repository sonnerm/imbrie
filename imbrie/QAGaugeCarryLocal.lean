import imbrie.QAGaugeCarryMass
import imbrie.QAGaugeCarryTime
import imbrie.I1RLDefs

/-! # Transporting a per-grade estimate through a local identification -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW I1RLDefs
namespace QAGauge.Track

variable {L : ℕ} {Y Z : GState L} {V : Finset (Fin L)} {C D : ℝ} {p : ℕ} {x : ℤ}

structure LocalMass (V : Finset (Fin L)) (Z : GState L) (C D : ℝ) : Prop where
  bound : ∀ x p, ∀ s : Finset (Name Z), (∀ i ∈ s, atGrade V Z x p i) →
    ∑ i ∈ s, (info Z i).mass ≤ (C+C) * D ^ p
  origin : ∀ i, aSupp Z i ⊆ V → ∀ p y α I, (Z.st.atom i).kind = .pos p y α I →
    1 ≤ p ∧ y ∈ I ∧ PKOutputs.IsInterval I ∧ I.card ≤ 183 * p
  grade : ∀ q, pSupp Z q ⊆ V → (Z.ori q).I.Nonempty → 1 ≤ (Z.st.pend.entry q).grade

theorem kind_transfer (E : LocIso V Y Z) {i : Y.st.aIdx} (h : aSupp Y i ⊆ V) (hp : (Y.st.atom i).IsPos) :
    (Z.st.atom (E.ea ⟨i,h⟩).1).kind = (Y.st.atom i).kind := by
  have he := E.ea_kind ⟨i,h⟩
  obtain ⟨p,s,α,I,hk⟩ := hp
  change I1ZDefs.eraseρ (Z.st.atom (E.ea ⟨i,h⟩).1).kind = I1ZDefs.eraseρ (Y.st.atom i).kind at he
  rw [hk] at he ⊢
  cases h' : (Z.st.atom (E.ea ⟨i,h⟩).1).kind <;> rw [h'] at he <;> simp [I1ZDefs.eraseρ] at he ⊢
  exact he

theorem local_mass (E : LocIso V Y Z) (h : SampleMass Z.st C D) : LocalMass V Y C D := by
  refine ⟨?_,?_,?_⟩
  · intro x p s hs
    rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight,add_mul]
    refine add_le_add ?_ ?_
    · have ha : ∀ i : s.toLeft, atGrade V Y x p (.inl i.1) := fun i =>
        hs _ (Finset.mem_toLeft.1 i.2)
      let a : s.toLeft → ASub V Y := fun i => ⟨i.1,(ha i).1.2⟩
      let f : s.toLeft → Z.st.aIdx := fun i => (E.ea (a i)).1
      have hi : Function.Injective f := fun i j he => Subtype.ext
        (congrArg (fun z : ASub V Y => z.1) (E.ea.injective (Subtype.ext he) : a i = a j))
      have hk : ∀ i, (Z.st.atom (f i)).kind = (Y.st.atom i.1).kind :=
        fun i => kind_transfer E (ha i).1.2 (ha i).1.1
      refine le_trans ?_ (h.pos x p (Finset.univ.image f) ?_)
      · rw [Finset.sum_image hi.injOn,← Finset.sum_coe_sort s.toLeft]
        exact le_of_eq (Finset.sum_congr rfl fun i _ => by simp only [Entry.mass,info,Atom.weight,hk])
      intro j hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 hj
      simp only [anchor, Atom.IsPos, Atom.grade,hk]
      exact ⟨(ha i).1.1,(ha i).2⟩
    · have ha : ∀ q : s.toRight, atGrade V Y x p (.inr q.1) := fun q =>
        hs _ (Finset.mem_toRight.1 q.2)
      let a : s.toRight → PSub V Y := fun q => ⟨q.1,(ha q).1.2,(ha q).1.1⟩
      let f : s.toRight → Z.st.pend.idx := fun q => (E.ep (a q)).1
      have hi : Function.Injective f := fun i j he => Subtype.ext
        (congrArg (fun z : PSub V Y => z.1) (E.ep.injective (Subtype.ext he) : a i = a j))
      refine le_trans ?_ (h.pend x p (Finset.univ.image f) ?_)
      · rw [Finset.sum_image hi.injOn,← Finset.sum_coe_sort s.toRight]
        exact le_of_eq (Finset.sum_congr rfl fun q _ => congrArg abs (E.ep_weight (a q)).symm)
      intro j hj
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.1 hj
      unfold f
      rw [E.ep_anchor,E.ep_grade]
      exact (ha q).2
  · intro i hi p y α I hk
    exact h.origin (E.ea ⟨i,hi⟩).1 _ _ _ _ ((kind_transfer E hi ⟨_,_,_,_,hk⟩).trans hk)
  · intro q hq hn
    exact (h.grade _).trans_eq (E.ep_grade ⟨q,hq,hn⟩)

end QAGauge.Track
