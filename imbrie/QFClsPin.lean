import imbrie.QPBXBlk
import imbrie.QPBXMono
import imbrie.QPBXWO

/-! # QFClsPin · dephasing calculus on `Op L`

Pure matrix algebra for the passive-tail induction (route (b), CP2-B section 7.1):
the dephasing `dph K`, block-diagonal operators `BlkD K`, compressions, the fold `G`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL QPBXW

namespace QFClsPin

variable {L : ℕ}

def dph (K : Finset (Fin L)) (X : Op L) : Op L := ∑ c ∈ labs K, proj K c * X * proj K c

def BlkD (K : Finset (Fin L)) (A : Op L) : Prop := ∀ c : Config L, Commute (proj K c) A

private theorem ite_pos' {α : Type*} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  simp only [h, ↓reduceIte]

private theorem ite_neg' {α : Type*} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by
  simp only [h, ↓reduceIte]

/-- 1 -/
theorem dph_apply (K : Finset (Fin L)) (X : Op L) (u v : Config L) :
    dph K X u v = if (∀ x ∈ K, u x = v x) then X u v else 0 := by
  unfold dph
  rw [Matrix.sum_apply]
  have h : ∀ c, (proj K c * X * proj K c) u v =
      (if Agree K c u then 1 else 0) * X u v * (if Agree K c v then 1 else 0) :=
    fun c => QPBXBlk.cmp_apply K c c X u v
  simp only [h]
  let z0 : Config L := fun x => if x ∈ K then u x else 0
  rw [Finset.sum_eq_single z0]
  · by_cases hk : ∀ x ∈ K, u x = v x
    · have h1 : Agree K z0 u := by intro x hx; simp [z0, hx]
      have h2 : Agree K z0 v := by intro x hx; simp [z0, hx, hk x hx]
      simp only [h1, h2, ite_pos' hk, ↓reduceIte, one_mul, mul_one]
    · have h2 : ¬ Agree K z0 v := by
        intro h2; apply hk; intro x hx
        have := h2 x hx
        simp [z0, hx] at this
        exact this.symm
      simp [h2, hk]
  · intro c hc hne
    by_cases h1 : Agree K c u
    · by_cases h2 : Agree K c v
      · exfalso; apply hne; funext x
        have hz' := (Finset.mem_filter.mp hc).2 x
        by_cases hx : x ∈ K
        · simp [z0, hx, h1 x hx]
        · simp [z0, hx, hz' hx]
      · simp [h2]
    · simp [h1]
  · intro hn
    exfalso; apply hn
    simp [labs, z0]
    intro x hx; simp [hx]

/-- 2 -/
theorem dph_add (K : Finset (Fin L)) (X Y : Op L) : dph K (X + Y) = dph K X + dph K Y := by
  ext u v
  simp only [dph_apply, Matrix.add_apply]
  split_ifs <;> simp

/-- 3 -/
theorem dph_sub (K : Finset (Fin L)) (X Y : Op L) : dph K (X - Y) = dph K X - dph K Y := by
  ext u v
  simp only [dph_apply, Matrix.sub_apply]
  split_ifs <;> simp

/-- 4 -/
theorem dph_smul (K : Finset (Fin L)) (a : ℂ) (X : Op L) : dph K (a • X) = a • dph K X := by
  ext u v
  simp only [dph_apply, Matrix.smul_apply]
  split_ifs <;> simp

/-- 5 -/
theorem dph_zero (K : Finset (Fin L)) : dph K (0 : Op L) = 0 := by
  ext u v
  simp only [dph_apply, Matrix.zero_apply]
  split_ifs <;> rfl

/-- 6 -/
theorem dph_sum {ι : Type*} (K : Finset (Fin L)) (s : Finset ι) (f : ι → Op L) :
    dph K (∑ i ∈ s, f i) = ∑ i ∈ s, dph K (f i) := by
  ext u v
  simp only [dph_apply, Matrix.sum_apply]
  split_ifs <;> simp

/-- 7 -/
theorem dph_dph (K : Finset (Fin L)) (X : Op L) : dph K (dph K X) = dph K X := by
  ext u v
  simp only [dph_apply]
  by_cases h : ∀ x ∈ K, u x = v x
  · simp only [ite_pos' h]
  · simp only [ite_neg' h]

/-- 8 -/
theorem dph_eq_zero_iff (K : Finset (Fin L)) (X : Op L) :
    dph K X = 0 ↔ ∀ u v, (∀ x ∈ K, u x = v x) → X u v = 0 := by
  constructor
  · intro h u v huv
    have := congrFun (congrFun h u) v
    rw [dph_apply, ite_pos' huv] at this
    exact this
  · intro h
    ext u v
    rw [dph_apply]
    split_ifs with hk
    · exact h u v hk
    · rfl

private theorem proj_mul_apply (K : Finset (Fin L)) (c : Config L) (A : Op L) (u v : Config L) :
    (proj K c * A) u v = if Agree K c u then A u v else 0 := by
  simp only [proj, Matrix.diagonal_mul]
  split_ifs <;> simp

private theorem mul_proj_apply (K : Finset (Fin L)) (c : Config L) (A : Op L) (u v : Config L) :
    (A * proj K c) u v = if Agree K c v then A u v else 0 := by
  simp only [proj, Matrix.mul_diagonal]
  split_ifs <;> simp

/-- 9 -/
theorem blkD_iff_entries (K : Finset (Fin L)) (A : Op L) :
    BlkD K A ↔ ∀ u v, ¬ (∀ x ∈ K, u x = v x) → A u v = 0 := by
  constructor
  · intro h u v huv
    let z0 : Config L := fun x => if x ∈ K then u x else 0
    have h1 : Agree K z0 u := by intro x hx; simp [z0, hx]
    have h2 : ¬ Agree K z0 v := by
      intro h2; apply huv; intro x hx
      have := h2 x hx
      simp [z0, hx] at this
      exact this.symm
    have e := congrFun (congrFun (h z0).eq u) v
    rw [proj_mul_apply, mul_proj_apply] at e
    simpa [h1, h2] using e
  · intro h c
    show proj K c * A = A * proj K c
    ext u v
    rw [proj_mul_apply, mul_proj_apply]
    by_cases hk : ∀ x ∈ K, u x = v x
    · have : Agree K c u ↔ Agree K c v := by
        constructor
        · intro h1 x hx; rw [← hk x hx]; exact h1 x hx
        · intro h1 x hx; rw [hk x hx]; exact h1 x hx
      by_cases h1 : Agree K c u
      · simp [h1, this.1 h1]
      · have h2 : ¬ Agree K c v := fun h2 => h1 (this.2 h2)
        simp [h1, h2]
    · rw [h u v hk]; simp

/-- 10 -/
theorem blkD_iff_dph (K : Finset (Fin L)) (A : Op L) : BlkD K A ↔ dph K A = A := by
  rw [blkD_iff_entries]
  constructor
  · intro h
    ext u v
    rw [dph_apply]
    split_ifs with hk
    · rfl
    · exact (h u v hk).symm
  · intro h u v hn
    have := congrFun (congrFun h u) v
    rw [dph_apply, ite_neg' hn] at this
    exact this.symm

/-- 11 -/
theorem dph_mul_left {K : Finset (Fin L)} {A : Op L} (hA : BlkD K A) (B : Op L) :
    dph K (A * B) = A * dph K B := by
  rw [blkD_iff_entries] at hA
  ext u v
  rw [dph_apply, Matrix.mul_apply, Matrix.mul_apply]
  have key : ∀ w, A u w * (dph K B w v) =
      if (∀ x ∈ K, u x = v x) then A u w * B w v else 0 := by
    intro w
    rw [dph_apply]
    by_cases h0 : A u w = 0
    · simp [h0]
    · have huw : ∀ x ∈ K, u x = w x := by
        by_contra hc
        exact h0 (hA u w hc)
      by_cases h2 : ∀ x ∈ K, u x = v x
      · have : ∀ x ∈ K, w x = v x := fun x hx => (huw x hx).symm.trans (h2 x hx)
        rw [ite_pos' this, ite_pos' h2]
      · have : ¬ ∀ x ∈ K, w x = v x := fun h3 => h2 fun x hx => (huw x hx).trans (h3 x hx)
        rw [ite_neg' this, ite_neg' h2, mul_zero]
  simp only [key]
  split_ifs <;> simp

/-- 12 -/
theorem dph_mul_right {K : Finset (Fin L)} {A : Op L} (hA : BlkD K A) (B : Op L) :
    dph K (B * A) = dph K B * A := by
  rw [blkD_iff_entries] at hA
  ext u v
  rw [dph_apply, Matrix.mul_apply, Matrix.mul_apply]
  have key : ∀ w, (dph K B u w) * A w v =
      if (∀ x ∈ K, u x = v x) then B u w * A w v else 0 := by
    intro w
    rw [dph_apply]
    by_cases h0 : A w v = 0
    · simp [h0]
    · have hwv : ∀ x ∈ K, w x = v x := by
        by_contra hc
        exact h0 (hA w v hc)
      by_cases h2 : ∀ x ∈ K, u x = v x
      · have : ∀ x ∈ K, u x = w x := fun x hx => (h2 x hx).trans (hwv x hx).symm
        rw [ite_pos' this, ite_pos' h2]
      · have : ¬ ∀ x ∈ K, u x = w x := fun h3 => h2 fun x hx => (h3 x hx).trans (hwv x hx)
        rw [ite_neg' this, ite_neg' h2, zero_mul]
  simp only [key]
  split_ifs <;> simp

/-- 13 -/
theorem blkD_mul {K : Finset (Fin L)} {A B : Op L} (hA : BlkD K A) (hB : BlkD K B) :
    BlkD K (A * B) := by
  rw [blkD_iff_dph] at hB ⊢
  rw [dph_mul_left hA, hB]

/-- 14 -/
theorem blkD_add {K : Finset (Fin L)} {A B : Op L} (hA : BlkD K A) (hB : BlkD K B) :
    BlkD K (A + B) := by
  rw [blkD_iff_dph] at hA hB ⊢
  rw [dph_add, hA, hB]

/-- 15 -/
theorem blkD_smul {K : Finset (Fin L)} {A : Op L} (a : ℂ) (hA : BlkD K A) :
    BlkD K (a • A) := by
  rw [blkD_iff_dph] at hA ⊢
  rw [dph_smul, hA]

/-- 16 -/
theorem blkD_one (K : Finset (Fin L)) : BlkD K (1 : Op L) := by
  rw [blkD_iff_entries]
  intro u v hn
  have : u ≠ v := fun h => hn (fun x _ => by rw [h])
  exact Matrix.one_apply_ne this

/-- 17 -/
theorem blkD_diagonal (K : Finset (Fin L)) (d : Config L → ℂ) : BlkD K (Matrix.diagonal d) := by
  rw [blkD_iff_entries]
  intro u v hn
  have : u ≠ v := fun h => hn (fun x _ => by rw [h])
  exact Matrix.diagonal_apply_ne _ this

/-- 18 -/
theorem blkD_proj (K S : Finset (Fin L)) (z : Config L) : BlkD K (proj S z) :=
  blkD_diagonal K _

/-- 19 -/
theorem blkD_dph (K : Finset (Fin L)) (X : Op L) : BlkD K (dph K X) := by
  rw [blkD_iff_dph, dph_dph]

/-- 20 -/
theorem dph_conjTranspose (K : Finset (Fin L)) (X : Op L) :
    dph K (Matrix.conjTranspose X) = Matrix.conjTranspose (dph K X) := by
  ext u v
  simp only [dph_apply, Matrix.conjTranspose_apply]
  by_cases h : ∀ x ∈ K, u x = v x
  · have h' : ∀ x ∈ K, v x = u x := fun x hx => (h x hx).symm
    simp only [ite_pos' h, ite_pos' h']
  · have h' : ¬ ∀ x ∈ K, v x = u x := fun h' => h fun x hx => (h' x hx).symm
    simp [h, h']

/-- 21 -/
theorem dph_schurK (K : Finset (Fin L)) (κ : Config L → Config L → ℝ) (X : Op L) :
    dph K (schurK κ X) = schurK κ (dph K X) := by
  ext u v
  simp only [QPBXW.schurK, Matrix.of_apply, dph_apply]
  split_ifs <;> simp

/-- 22 -/
theorem dph_antisym (K : Finset (Fin L)) (X : Op L) :
    dph K (PX.antisym X) = PX.antisym (dph K X) := by
  unfold PX.antisym
  rw [dph_smul, dph_sub, dph_conjTranspose]

/-- 23 -/
theorem dph_shellHom (K : Finset (Fin L)) (c : ℝ) (κ : Config L → Config L → ℝ) (X : Op L) :
    dph K (QPBXMono.shellHom c κ X) = QPBXMono.shellHom c κ (dph K X) := by
  simp only [QPBXMono.shellHom, AddMonoidHom.mk'_apply]
  show dph K (((c : ℝ) : ℂ) • PX.antisym (schurK κ X)) =
    ((c : ℝ) : ℂ) • PX.antisym (schurK κ (dph K X))
  rw [dph_smul, dph_antisym, dph_schurK]

/-- 24 -/
theorem dph_comm {K : Finset (Fin L)} {A : Op L} (hA : BlkD K A) (Y : Op L) :
    dph K (PX.comm A Y) = PX.comm A (dph K Y) := by
  unfold PX.comm
  rw [dph_sub, dph_mul_left hA, dph_mul_right hA]

private theorem G_succ {m : ℕ} (x : Op L) (φ : Fin (m + 1) → Op L) :
    QPBXMono.G x φ = QPBXMono.G (PX.comm (φ 0) x) (fun k => φ k.succ) := by
  simp [QPBXMono.G, List.ofFn_succ]

private theorem G_zero_seed : ∀ {m : ℕ} (φ : Fin m → Op L), QPBXMono.G (0 : Op L) φ = 0
  | 0, φ => by simp [QPBXMono.G]
  | m + 1, φ => by
      rw [G_succ]
      have : PX.comm (φ 0) (0 : Op L) = 0 := by simp [PX.comm]
      rw [this]
      exact G_zero_seed _

/-- 25 -/
theorem dph_G {K : Finset (Fin L)} {m : ℕ} {φ : Fin m → Op L} (hφ : ∀ k, BlkD K (φ k))
    (x : Op L) : dph K (QPBXMono.G x φ) = QPBXMono.G (dph K x) φ := by
  induction m generalizing x with
  | zero => simp [QPBXMono.G]
  | succ m ih =>
      rw [G_succ, G_succ]
      rw [ih (fun k => hφ k.succ), dph_comm (hφ 0)]

/-- 26 -/
theorem dph_G_eq_zero {K : Finset (Fin L)} {m : ℕ} {φ : Fin m → Op L}
    (hφ : ∀ k, BlkD K (φ k)) {x : Op L} (hx : dph K x = 0) :
    dph K (QPBXMono.G x φ) = 0 := by
  rw [dph_G hφ, hx, G_zero_seed]

/-- 27 -/
theorem cmp_dph {K S : Finset (Fin L)} (hK : K ⊆ S) {z z' : Config L}
    (hz : ∀ x ∈ K, z x = z' x) (X : Op L) : cmp S z z' (dph K X) = cmp S z z' X := by
  ext u v
  rw [QPBXBlk.cmp_apply, QPBXBlk.cmp_apply, dph_apply]
  by_cases h1 : Agree S z u
  · by_cases h2 : Agree S z' v
    · have : ∀ x ∈ K, u x = v x := fun x hx => by
        rw [h1 x (hK hx), h2 x (hK hx), hz x hx]
      simp only [h1, h2, ite_pos' this, ↓reduceIte, one_mul, mul_one]
    · simp [h2]
  · simp [h1]

/-- 28 -/
theorem cmp_eq_zero_of_dph {K S : Finset (Fin L)} (hK : K ⊆ S) {z z' : Config L}
    (hz : ∀ x ∈ K, z x = z' x) {X : Op L} (h0 : dph K X = 0) : cmp S z z' X = 0 := by
  rw [← cmp_dph hK hz X, h0]
  simp [QPBXW.cmp]

/-- 29 -/
theorem blkD_cmp {K S : Finset (Fin L)} (hK : K ⊆ S) {z z' : Config L}
    (hz : ∀ x ∈ K, z x = z' x) (X : Op L) : BlkD K (cmp S z z' X) := by
  rw [blkD_iff_entries]
  intro u v hn
  rw [QPBXBlk.cmp_apply]
  by_cases h1 : Agree S z u
  · by_cases h2 : Agree S z' v
    · exfalso; apply hn; intro x hx
      rw [h1 x (hK hx), h2 x (hK hx), hz x hx]
    · simp [h2]
  · simp [h1]

/-- 30 -/
theorem dph_cmp_eq_zero {K S : Finset (Fin L)} {z z' : Config L} {x : Fin L} (hxK : x ∈ K)
    (hxS : x ∈ S) (hne : z x ≠ z' x) (X : Op L) : dph K (cmp S z z' X) = 0 := by
  rw [dph_eq_zero_iff]
  intro u v huv
  rw [QPBXBlk.cmp_apply]
  by_cases h1 : Agree S z u
  · by_cases h2 : Agree S z' v
    · exfalso; apply hne
      rw [← h1 x hxS, ← h2 x hxS, huv x hxK]
    · simp [h2]
  · simp [h1]

/-- 31 -/
theorem dph_comm_eq_zero {K : Finset (Fin L)} {A B : Op L} (hA : BlkD K A) (hB : dph K B = 0) :
    dph K (A * B - B * A) = 0 := by
  rw [dph_sub, dph_mul_left hA, dph_mul_right hA, hB]
  simp

/-- 32 -/
theorem dph_comm_of_blocks {K : Finset (Fin L)} {A B : Op L} (hA : BlkD K A)
    (hc : ∀ c ∈ labs K, Commute (proj K c * A * proj K c) (proj K c * B * proj K c)) :
    dph K (A * B - B * A) = 0 := by
  unfold dph
  refine Finset.sum_eq_zero fun c hcm => ?_
  have hAc : proj K c * A = A * proj K c := (hA c).eq
  have hP : proj K c * proj K c = proj K c := QPBXBlk.proj_idem K c
  have h := (hc c hcm).eq
  set P := proj K c with hPdef
  have e1 : P * A * P = A * P := by rw [hAc, mul_assoc, hP]
  have e1' : P * (P * A * P) = P * A * P := by
    rw [← mul_assoc P (P * A) P, ← mul_assoc P P A, hP]
  have e2 : P * (A * B) * P = (P * A * P) * (P * B * P) := by
    rw [e1]
    calc P * (A * B) * P = (P * A) * B * P := by simp only [mul_assoc]
      _ = (A * P) * B * P := by rw [hAc]
      _ = A * (P * P) * B * P := by rw [hP]
      _ = (A * P) * (P * B * P) := by simp only [mul_assoc]
  have e3 : P * (B * A) * P = (P * B * P) * (P * A * P) := by
    symm
    calc (P * B * P) * (P * A * P) = P * B * (P * (P * A * P)) := by simp only [mul_assoc]
      _ = P * B * (P * A * P) := by rw [e1']
      _ = P * (B * A) * P := by rw [e1]; simp only [mul_assoc]
  rw [mul_sub, sub_mul, e2, e3, h, sub_self]

/-- 33 -/
theorem dph_dph_of_subset {K K' : Finset (Fin L)} (h : K ⊆ K') (X : Op L) :
    dph K (dph K' X) = dph K' X ∧ dph K' (dph K X) = dph K' X := by
  have hsub : ∀ u v : Config L, (∀ x ∈ K', u x = v x) → ∀ x ∈ K, u x = v x :=
    fun u v hh x hx => hh x (h hx)
  constructor
  · ext u v
    simp only [dph_apply]
    by_cases hk' : ∀ x ∈ K', u x = v x
    · simp only [ite_pos' hk', ite_pos' (hsub u v hk')]
    · simp only [ite_neg' hk', ite_self]
  · ext u v
    simp only [dph_apply]
    by_cases hk' : ∀ x ∈ K', u x = v x
    · simp only [ite_pos' hk', ite_pos' (hsub u v hk')]
    · simp only [ite_neg' hk']

end QFClsPin
