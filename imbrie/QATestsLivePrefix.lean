import imbrie.QUSupDec
import imbrie.I1ZRoster
import imbrie.I1YSkel

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open ImbrieModel
open Birth.Stage (Numerics Cutoff)
open I1ZRoster I1YSkel QUSup

variable {L : ℕ} {ω : Disorder}

section
variable {o : ℤ} {b : Bool}

/-- At degree two and above a nonzero term cannot be an isolated,
unrenormalized transverse leaf. Its entire visit avoids decoupled sites. -/
def CleanTerm (ω : Disorder) (o : ℤ) (x : Prefix.Term L b) (y : RT L) : Prop :=
  Qd ω o x y ∧ (2 ≤ x.degree → x.row ≠ 0 → VisOff (L := L) ω o x.visit)

theorem clean_bracket (g : Prefix.Generator L) (x : Prefix.Regular L) (y y' y'' : RT L)
    (hg : Qd ω o g y) (hx : Qd ω o x y') : CleanTerm ω o (Prefix.bracket g x) y'' := by
  refine ⟨qd_bracket ω o _ _ _ _ _ hg hx,fun _ hn => ?_⟩
  have hrow : ∀ s, (Prefix.bracket g x).row s =
      g.row s * x.row (s + g.flip) - x.row s * g.row (s + x.flip) := fun _ => rfl
  have hJ : Prefix.Joins g.visit x.visit := by
    by_contra h
    exact hn (bracket_row_sep g x h)
  rcases hg with g0 | ⟨z, hz, _, hgf, hgr⟩ | ⟨⟨_, hgr⟩, hgv⟩
  · exfalso; apply hn; funext s; rw [hrow]; simp [g0]
  · rcases hx with x0 | ⟨z', _, _, _, hxr⟩ | ⟨⟨_, hxr⟩, _⟩
    · exfalso; apply hn; funext s; rw [hrow]; simp [x0]
    · exfalso; apply hn; funext s
      rw [Pi.zero_apply, hrow, hxr (s + g.flip) s, hgr (s + x.flip) s]; ring
    · exfalso; apply hn; funext s
      rw [Pi.zero_apply, hrow, hgf, hxr (s + Pi.single z 1) s (add_single_off ω o s hz),
        hgr (s + x.flip) s]; ring
  · rcases hx with x0 | ⟨z', hz', _, hxf, hxr⟩ | ⟨_, hxv⟩
    · exfalso; apply hn; funext s; rw [hrow]; simp [x0]
    · exfalso; apply hn; funext s
      rw [Pi.zero_apply, hrow, hxf, hgr (s + Pi.single z' 1) s (add_single_off ω o s hz'),
        hxr (s + g.flip) s]; ring
    intro i hi
    rcases hull_mem hJ hi with h | h
    · exact hgv i h
    exact hxv i h

theorem clean_scale (c : ℝ) (x : Prefix.Regular L) (y y' : RT L) (h : CleanTerm ω o x y) :
    CleanTerm ω o (Prefix.scale c x) y' :=
  ⟨qd_scale ω o c x y y' h.1,fun h₂ hn => h.2 h₂ (fun h₀ => hn (scale_row_zero c h₀))⟩

theorem clean_inv (χ : Cutoff) (n : Numerics) (x : Prefix.Regular L) (y y' : RT L)
    (h : CleanTerm ω o x y) : CleanTerm ω o (Prefix.invert χ n ω o x) y' := by
  refine ⟨qd_invert ω o χ n _ _ _ h.1,fun h₂ hn => h.2 h₂ ?_⟩
  intro h₀
  apply hn
  funext s
  show χ.fδ _ _ * x.row s = 0
  simp [h₀]

theorem clean_res (χ : Cutoff) (n : Numerics) (x : Prefix.Regular L) (y y' : RT L)
    (h : CleanTerm ω o x y) : CleanTerm ω o (Prefix.residual χ n ω o x) y' := by
  refine ⟨qd_residual ω o χ n _ _ _ h.1,fun h₂ hn => h.2 h₂ ?_⟩
  intro h₀
  apply hn
  funext s
  show x.row s - Prefix.gap ω o x s * (χ.fδ _ _ * x.row s) = 0
  simp [h₀]

theorem clean_leaf (γ : ℝ) (i : Fin L) (y : RT L) :
    CleanTerm ω o (Prefix.leaf γ ω o i) y :=
  ⟨qd_leaf ω o γ i _, fun h₂ => False.elim ((by decide : ¬ 2 ≤ 1) h₂)⟩

theorem clean_run (ω : Disorder) (o : ℤ) (χ : Cutoff) (n : Numerics)
    (m : ℤ → Bool) (γ : ℝ) :
    RunClosed (L := L) χ n m γ ω o (CleanTerm ω o) (CleanTerm ω o) where
  leaf := fun i _ => clean_leaf γ i _
  diag := fun x y _ h => clean_scale _ x y _ h
  off := fun x y _ h => clean_scale _ x y _ h
  gen := fun x y _ h => clean_inv χ n _ _ _ (clean_scale _ x y y h)
  br := fun g g' x y _ hg _ hx => clean_bracket g x g' y _ hg.1 hx.1
  sc := fun c x y _ h => clean_scale (c : ℝ) x y _ h

theorem clean_pend (ω : Disorder) (o : ℤ) (χ : Cutoff) (n : Numerics)
    (m : ℤ → Bool) (γ : ℝ) :
    PendClosed (L := L) χ n m γ ω o (CleanTerm ω o) (CleanTerm ω o) (CleanTerm ω o) where
  soft := fun i _ => clean_leaf γ i _
  res := fun x y _ h => clean_res χ n _ _ _ (clean_scale _ x y y h)
  br := fun g g' x y _ hg _ hx => clean_bracket g x g' y _ hg.1 hx.1
  sc := fun c x y _ h => clean_scale (c : ℝ) x y _ h

end

end QATests
