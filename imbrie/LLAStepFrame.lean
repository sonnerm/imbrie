import imbrie.LLAStepConditional
import imbrie.LLAStepEmbed

/-!
# The frame of a restricted product on a subinterval

`existsIntervalFrame`: proved exactly as stated (`ExistsIntervalFrame`), by induction on `m`
with `V_{m+1} = u_m * V_m`, `u_m = exp g_m`, `embed I g_m = (restrictTo (A m) (sites I)).total`.
-/

open Matrix MBL MFI NormedSpace

noncomputable section

namespace ImbrieModel.LLAStep

open BoundedMBL (Interaction)
open ImbrieModel.FrozenSector (Interval)
open ImbrieModel.IntervalAverage (restrictTo supportedOn_total_restrictTo)

namespace Frame

/-- One step: a skew supported generator is the image of a skew `g`, and conjugation by its
exponentials is the embedding of the conjugation by the unitary `exp g`. -/
theorem step {L n : ℕ} (I : Interval L n) (G : Op L) (hS : SupportedOn (sites I) G)
    (hG : star G = -G) :
    ∃ u : unitaryGroup (Config n) ℂ, ∀ O : Op n,
      exp (-G) * embed I O * exp G = embed I (star (u : Op n) * O * (u : Op n)) := by
  obtain ⟨g, hg⟩ := embedSurjective_statement L n I G hS
  have hskew : star g = -g := by
    apply embed_injective I
    rw [embed_star, hg, hG]
    have := map_neg (embedHom I) g
    rw [embedHom_apply, embedHom_apply] at this
    rw [this, hg]
  have hu : exp g ∈ unitary (Op n) :=
    by
      rw [Unitary.mem_iff, star_exp, hskew, ← Matrix.exp_add_of_commute _ _ (Commute.refl g).neg_left,
        ← Matrix.exp_add_of_commute _ _ (Commute.refl g).neg_right, neg_add_cancel, add_neg_cancel,
        exp_zero, and_self_iff]
  refine ⟨⟨exp g, hu⟩, fun O => ?_⟩
  have h1 : exp G = embed I (exp g) := by rw [embedExp_statement, hg]
  have h2 : exp (-G) = embed I (star (exp g)) := by
    have e : exp (-G) = exp (embed I (-g)) := by
      have := map_neg (embedHom I) g
      rw [embedHom_apply, embedHom_apply] at this
      rw [this, hg]
    rw [e, ← embedExp_statement, star_exp, hskew]
  show _ = embed I (star (exp g) * O * exp g)
  rw [h1, h2, embed_mul, embed_mul]

theorem frame_aux {L n : ℕ} (I : Interval L n) {κ : ℕ → Type} [∀ j, Fintype (κ j)]
    (A : (j : ℕ) → Interaction L (κ j)) (m : ℕ)
    (h : ∀ j < m, ∀ x, star ((A j).term x) = -(A j).term x) :
    ∃ V : unitaryGroup (Config n) ℂ, ∀ O : Op n,
      heis (restrictFamily A (sites I)) m (embed I O)
        = embed I (star (V : Op n) * O * (V : Op n)) := by
  induction m with
  | zero =>
    refine ⟨1, fun O => ?_⟩
    change embed I O = embed I (star (1 : Op n) * O * 1)
    simp
  | succ m ih =>
    obtain ⟨V, hV⟩ := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hsk : star (restrictTo (A m) (sites I)).total = -(restrictTo (A m) (sites I)).total :=
      restrictSkew L (κ m) (A m) (sites I) (h m (Nat.lt_succ_self m))
    obtain ⟨u, hu⟩ := step I _ (supportedOn_total_restrictTo (A m) (sites I)) hsk
    refine ⟨u * V, fun O => ?_⟩
    show heis (restrictFamily A (sites I)) m
      (exp (-(restrictTo (A m) (sites I)).total) * embed I O
        * exp (restrictTo (A m) (sites I)).total) = _
    rw [hu O, hV]
    exact congrArg (embed I) (by
      change _ = star ((u : Op n) * (V : Op n)) * O * ((u : Op n) * (V : Op n))
      simp only [star_mul, mul_assoc])

end Frame

theorem existsIntervalFrame : ExistsIntervalFrame := by
  intro L n I κ _ A m h
  exact Frame.frame_aux I A m h

end ImbrieModel.LLAStep
