import imbrie.PrefixInventoryDefs

noncomputable section
open MBL Matrix
open scoped Classical
namespace ImbrieModel.Prefix.Inventory
open Birth.Geometry (Ival)
open Birth.Stage (Cutoff Numerics)
variable {L : ℕ} {b : Bool}

theorem hull_len (I J : Ival) (h : Joins I J) : (I.hull J).len ≤ I.len + J.len := by
  unfold Joins Ival.hi at h
  simp only [Ival.hull,Ival.ofEnds,Ival.hi,Ival.len]
  omega

theorem hull_covers (I J : Ival) (h : Joins I J) {i : ℤ} (hi : (I.hull J).Mem i) :
    I.Mem i ∨ J.Mem i := by
  simp only [Joins,Ival.Mem,Ival.hull,Ival.ofEnds,Ival.hi] at *
  omega

def Good (mask : ℤ → Bool) (o : ℤ) (x : Term L b) := Short x ∧ Anchored mask o x

theorem good_layer {mask : ℤ → Bool} {o : ℤ} {gs : List (Generator L)} {xs : List (Regular L)}
    (G : ∀ g ∈ gs, Short g) (X : ∀ x ∈ xs, Good mask o x) (k : ℕ) :
    ∀ y ∈ layer gs xs k, Good mask o y := by
  induction k with
  | zero => exact X
  | succ k ih =>
    intro y hy
    obtain ⟨g,hg,h⟩ := List.mem_flatMap.mp hy
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
    split at h
    · rename_i join
      obtain rfl := List.mem_singleton.mp h
      obtain ⟨hs,z,hz,hm⟩ := ih x hx
      obtain ⟨a,b⟩ := Ival.right_le_hull g.visit x.visit
      exact ⟨(hull_len _ _ join).trans (Nat.add_le_add (G g hg) hs),z,⟨a.trans hz.1,hz.2.trans b⟩,hm⟩
    · contradiction

theorem good_correction {mask : ℤ → Bool} {o : ℤ} {gs : List (Generator L)} {xs ys : List (Regular L)}
    (G : ∀ g ∈ gs, Short g) (X : ∀ x ∈ xs, Good mask o x) (Y : ∀ y ∈ ys, Good mask o y) (k : ℕ) :
    ∀ z ∈ correction gs xs ys k, Good mask o z := by
  intro z hz
  rcases List.mem_append.mp hz with h | h
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact good_layer G X _ x hx
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact good_layer G Y _ x hx

theorem run_geometry (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool) (γ : ℝ)
    (ω : Disorder) (o : ℤ) (L k : ℕ) :
    let s := run χ n N mask γ ω o L k
    (∀ x ∈ s.diagonal, Good mask o x) ∧ ∀ x ∈ s.regular, Good mask o x := by
  induction k with
  | zero =>
    refine ⟨by simp [run,initial],?_⟩
    intro x hx
    obtain ⟨hx,hm⟩ := List.mem_filter.mp hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact ⟨le_rfl,i.val,⟨le_rfl,le_rfl⟩,hm⟩
  | succ k ih =>
    let s := run χ n N mask γ ω o L k
    let c := s.regular.filter (select (k+1))
    let carry := s.regular.filter fun x => !select (k+1) x
    let ds := s.diagonal ++ c.map diagonalPart
    let off := c.map offPart
    let gs := generators χ n ω o (k+1) s
    have chosen : ∀ x ∈ c, Good mask o x := fun x hx => ih.2 x (List.mem_filter.mp hx).1
    have rest : ∀ x ∈ carry, Good mask o x := fun x hx => ih.2 x (List.mem_filter.mp hx).1
    have D : ∀ x ∈ ds, Good mask o x := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact ih.1 _ h
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
        exact chosen z hz
    have O : ∀ x ∈ off, Good mask o x := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      exact chosen z hz
    have G : ∀ g ∈ gs, Short g := by
      intro g hg
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hg
      exact (O _ hz).1
    refine ⟨D,?_⟩
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact rest _ h
    · obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp h
      exact good_correction G O (fun y hy => (List.mem_append.mp hy).elim (D y) (rest y)) p x hp

theorem amp_scale (c : ℝ) (x : Regular L) : amp (scale c x) ≤ |c| * amp x :=
  amp_le _ fun s => by simpa [scale,abs_mul] using
    mul_le_mul_of_nonneg_left (abs_row_le_amp x s) (abs_nonneg c)

theorem amp_bracket (g : Generator L) (x : Regular L) : amp (bracket g x) ≤ 2 * amp g * amp x := by
  apply amp_le
  intro s
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  have a := mul_le_mul (abs_row_le_amp g s) (abs_row_le_amp x (s+g.flip)) (abs_nonneg _) (amp_nonneg _)
  have b := mul_le_mul (abs_row_le_amp x s) (abs_row_le_amp g (s+x.flip)) (abs_nonneg _) (amp_nonneg _)
  linarith [mul_comm (amp g) (amp x)]

theorem cutoff_lower (n : Numerics) {ω : Disorder} {o : ℤ} {mask : ℤ → Bool} {x : Regular L}
    (A : Anchored mask o x) (hm : ∀ z, mask z = true → n.τ0 ≤ |transverse ω z|)
    (ε : 0 < n.ε) : δstar n ≤ cutoff n ω o x.visit := by
  obtain ⟨z,hz,hard⟩ := A
  let I : Ival := ⟨o+x.visit.lo,x.visit.span⟩
  have zi : o+z ∈ I.sites := by
    apply Finset.mem_Icc.mpr
    obtain ⟨lo,hi⟩ := hz
    simp only [I,Ival.hi] at *
    constructor <;> omega
  have hs := Finset.single_le_sum (s := I.sites) (f := fun a => field ω a ^ 2 + transverse ω a ^ 2)
    (fun a _ => by positivity) zi
  have hr : |transverse ω (o+z)| ≤ Birth.Records.radius I ω := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    apply le_trans _ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    linarith [sq_nonneg (field ω (o+z))]
  exact mul_le_mul_of_nonneg_right ((hm _ hard).trans hr) (Real.rpow_nonneg ε.le _)

theorem amp_invert (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (x : Regular L)
    {C δ : ℝ} (C0 : 0 ≤ C) (bound : ∀ u, |χ.χ u| ≤ C) (hδ : 0 < δ)
    (lo : δ ≤ cutoff n ω o x.visit) : amp (invert χ n ω o x) ≤ (C/δ)*amp x := by
  apply amp_le
  intro s
  change |χ.fδ _ _ * x.row s| ≤ _
  rw [abs_mul]
  apply mul_le_mul _ (abs_row_le_amp x s) (abs_nonneg _) (div_nonneg C0 hδ.le)
  let r := cutoff n ω o x.visit
  let u := gap ω o x s
  change |χ.χ (u/r) / u| ≤ _
  by_cases h : |u| ≤ r
  · rw [χ.zero _ (by rw [abs_div,abs_of_pos (hδ.trans_le lo),div_le_one (hδ.trans_le lo)]; exact h)]
    simp [div_nonneg C0 hδ.le]
  · rw [abs_div]
    exact div_le_div₀ C0 (bound _) hδ (lo.trans (le_of_not_ge h))

end ImbrieModel.Prefix.Inventory
