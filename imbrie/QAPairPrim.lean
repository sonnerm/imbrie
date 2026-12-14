import imbrie.QAPairRay

/-! # The two-point invariant for leaves, scalars and commutators -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel ImbrieModel.CrowdedRun
open ImbrieModel.Birth.Geometry (Ival)

namespace QAPair
variable {D : Setup} {L : ℕ} {J : Move D}

theorem leaf (J : Move D) (i : Fin L) :
    Reg J 1 (fun w => Prefix.leaf D.γ w D.o i) (I1ZRoster.rLeaf i) := by
  refine ⟨fun _ => rfl, ⟨Prefix.Inventory.local_leaf _ _, Int.natCast_nonneg _, ?_⟩, fun _ => ?_⟩
  · intro t h s
    have he : t * transverse J.x (D.o+i.val) = transverse J.y (D.o+i.val) :=
      (h.2.1 _ (by simp [Prefix.Inventory.box, I1ZRoster.rLeaf, Ival.Mem, Ival.point, Ival.hi])).2
    change D.γ * transverse J.y (D.o+i.val) = t * (D.γ * transverse J.x (D.o+i.val))
    rw [← he]
    ring
  have hk := J.kp
  have hw : wt D 1 (I1ZRoster.rLeaf i) = 2 * |D.γ| := by
    simp only [wt, I1ZRoster.rLeaf, base, pow_one, Rat.cast_one, mul_one]
    field_simp
  have hh (w : Disorder) (h : ∀ j, D.o ≤ j → |transverse w j| ≤ 1) :
      |D.γ * transverse w (D.o + i.val)| ≤ cap D.o w (I1ZRoster.rLeaf i).visit * (2 * |D.γ| / 2) := by
    have h1 : |transverse w (D.o + i.val)| ≤ cap D.o w (I1ZRoster.rLeaf i).visit :=
      le_min (h _ (le_add_of_nonneg_right (Int.natCast_nonneg _)))
        (QUJetOcc.abs_transverse_le_radius w (QUJetOcc.mem_sites (by
          simp [Prefix.Inventory.box, I1ZRoster.rLeaf, Ival.Mem, Ival.hi, Ival.point])))
    rw [abs_mul, mul_comm, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  simp only [Bool.false_eq_true, ↓reduceIte, hw]
  refine ⟨by positivity, hh J.x J.tx, hh J.y J.ty, ?_⟩
  change |D.γ * transverse J.y (D.o + i.val) - D.γ * transverse J.x (D.o + i.val)| ≤ _
  rw [← mul_sub, abs_mul]
  have hδ := J.δ0
  have hδ' := (le_div_iff₀ J.mp).mpr (mul_le_of_le_one_right hδ J.mu)
  exact mul_le_mul (by linarith [abs_nonneg D.γ]) ((J.tr _).trans hδ') (abs_nonneg _)
    (by positivity)

variable {c : ℝ} {f : Disorder → Prefix.Regular L} {y : I1ZRoster.RT L}
theorem scale (hf : Reg J c f y) (a : ℝ) (q : ℚ) (ha : a = (q : ℝ)) (hq : 0 ≤ q) :
    Reg J c (fun x => Prefix.scale a (f x)) (I1ZRoster.rScale q y) := by
  refine ⟨hf.1, ⟨Prefix.Inventory.local_map hf.2.1.1 (Prefix.scale a)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl), hf.2.1.2.1, ?_⟩, fun s => ?_⟩
  · intro t h s
    have he := hf.2.1.2.2 t h s
    simp only [Prefix.scale, he, Bool.false_eq_true, ↓reduceIte]
    ring
  have hw : wt D c (I1ZRoster.rScale q y) = a * wt D c y := by
    simp only [wt, I1ZRoster.rScale, Rat.cast_mul, ha]
    ring
  simp only [Bool.false_eq_true, ↓reduceIte, hw]
  exact (hf.2.2 s).scalar a (ha.symm ▸ Rat.cast_nonneg.mpr hq)

theorem off (hf : Reg J c f y) : Reg J c (fun x => Prefix.offPart (f x)) (I1YRoster.yOff y) := by
  have he : (fun x => Prefix.offPart (f x)) = fun x => Prefix.scale (I1YRoster.oFlag y : ℝ) (f x) := by
    funext x
    unfold Prefix.offPart I1YRoster.oFlag
    rw [(I1ZSkel.sk_eq_iff.mp (hf.1 x)).2.2]
    split_ifs <;> simp
  rw [he]
  exact scale hf _ _ rfl (by unfold I1YRoster.oFlag; split <;> norm_num)

theorem diag (hf : Reg J c f y) : Reg J c (fun x => Prefix.diagonalPart (f x)) (I1YRoster.yDiag y) := by
  have he : (fun x => Prefix.diagonalPart (f x)) = fun x => Prefix.scale (I1YRoster.dFlag y : ℝ) (f x) := by
    funext x
    unfold Prefix.diagonalPart I1YRoster.dFlag
    rw [(I1ZSkel.sk_eq_iff.mp (hf.1 x)).2.2]
    split_ifs <;> simp
  rw [he]
  exact scale hf _ _ rfl (by unfold I1YRoster.dFlag; split <;> norm_num)


theorem bracket {g : Disorder → Prefix.Generator L} {z : I1ZRoster.RT L} (hg : Reg J 1 g z)
    (hf : Reg J c f y) :
    Reg J c (fun w => Prefix.bracket (g w) (f w)) (I1ZRoster.rBracket z y) := by
  refine ⟨?_, ⟨Prefix.Inventory.local_bracket hg.2.1.1 hf.2.1.1, le_min hg.2.1.2.1 hf.2.1.2.1, ?_⟩, fun s => ?_⟩
  · intro w
    have eg := I1ZSkel.sk_eq_iff.mp (hg.1 w)
    have ef := I1ZSkel.sk_eq_iff.mp (hf.1 w)
    apply I1ZSkel.sk_eq_iff.mpr
    simp only [Prefix.bracket, I1ZRoster.rBracket, eg.1, eg.2.1, eg.2.2, ef.1, ef.2.1, ef.2.2, and_self]
  · intro t h s
    have hs := hg.2.1.2.2 t (h.sub (Ival.left_le_hull _ _))
    have ht := hf.2.1.2.2 t (h.sub (Ival.right_le_hull _ _))
    simp only [Prefix.bracket, ← hg.2.1.1.flip, ← hf.2.1.1.flip, hs, ht, Bool.false_eq_true, ↓reduceIte]
    ring
  · have hw : wt D c (I1ZRoster.rBracket z y) = 2 * (K D * wt D 1 z * wt D c y) := by
      simp only [wt, I1ZRoster.rBracket, Rat.cast_mul, Rat.cast_ofNat, pow_add]
      have hk := J.kp
      field_simp
    have hp := (hg.2.2 s).prod (hf.2.2 (s + z.flip)) (cap_le _ _ y.visit)
    have hq := (hg.2.2 (s + y.flip)).prod (hf.2.2 s) (cap_le _ _ y.visit)
    have hv := Ival.right_le_hull z.visit y.visit
    simp only [Bool.false_eq_true, ↓reduceIte, hw, Prefix.bracket,
      (I1ZSkel.sk_eq_iff.mp (hg.1 J.x)).2.2, (I1ZSkel.sk_eq_iff.mp (hg.1 J.y)).2.2,
      (I1ZSkel.sk_eq_iff.mp (hf.1 J.x)).2.2, (I1ZSkel.sk_eq_iff.mp (hf.1 J.y)).2.2]
    rw [mul_comm ((f J.x).row s), mul_comm ((f J.y).row s)]
    exact (hp.sub hq).grow (cap_mono _ _ hv) (cap_mono _ _ hv)

end QAPair
