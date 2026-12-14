import imbrie.IntervalGradedReach

/-! # Holes in the interval-graded run must be bridged

A nested commutator row vanishes as soon as one generator neither reads the
flips inside it nor is read by them. In the interval-graded run every
generator reads the collar `pad (3*cut k)` of its interval, so a nonzero row
of a new key chains its pieces together with gaps of at most `3*cut k` sites.
The charged holes are then at most `3*cut k` per child, and the degree of a
new key is at most four times the degree of the layer key it refines.
-/

noncomputable section
open MBL Finset BoundedMBL.Interaction
open BoundedMBL (pad)
open BoundedMBL.Multiscale (Region)
namespace ImbrieModel.GraphRotation.IntervalGraded
open GraphPhysicalClasses
open GraphRecursion (row out)
attribute [local instance] Classical.propDecidable
variable {L N : ℕ}

/-- A function of the spins that only reads the sites in `W`. -/
def Reads (W : Region L) (f : Config L → ℝ) : Prop :=
  ∀ s t, (∀ j ∈ W, s j = t j) → f s = f t

theorem Reads.mono {W V : Region L} {f : Config L → ℝ} (hf : Reads W f) (sub : W ⊆ V) :
    Reads V f :=
  fun s t agree => hf s t fun j hj => agree j (sub hj)

theorem Reads.shift {W : Region L} {f : Config L → ℝ} (hf : Reads W f) {a : Config L}
    (dis : Disjoint W (maskSites a)) (s : Config L) : f (s+a) = f s := by
  apply hf
  intro j hj
  have miss : j ∉ maskSites a := fun hit => disjoint_left.mp dis hj hit
  have zero : a j = 0 := by simpa [maskSites] using miss
  simp [zero]

theorem reads_of_local {o : ℤ} {W : Region L} {f : FieldRow L} (hf : LocalOn o W f)
    (h : ℤ → ℝ) : Reads W (f h) :=
  fun s t agree => hf h h s t (fun _ _ => rfl) agree

/-! ## Ordered rows -/

/-- One bracket vanishes when the generator does not see the inner output
mask and the inner row does not see the generator's mask. -/
theorem row_cons_zero (b a : Config L) (U g : Config L → ℝ)
    (l : List (Config L × (Config L → ℝ)))
    (hg : ∀ s, g (s + out b l) = g s) (hr : ∀ s, row b U l (s+a) = row b U l s)
    (s : Config L) : row b U ((a,g) :: l) s = 0 := by
  simp only [row, hg, hr]
  ring

/-- A vanishing inner row kills every outer bracket. -/
theorem row_append_zero (b : Config L) (U : Config L → ℝ)
    (l₁ l : List (Config L × (Config L → ℝ))) (zero : ∀ s, row b U l s = 0)
    (s : Config L) : row b U (l₁ ++ l) s = 0 := by
  induction l₁ generalizing s with
  | nil => exact zero s
  | cons x l₁ ih => simp only [List.cons_append, row, ih, mul_zero, zero_mul, sub_zero]

theorem row_reads {W : Region L} (b : Config L) (U : Config L → ℝ)
    (l : List (Config L × (Config L → ℝ)))
    (seed : Reads W U) (kids : ∀ x ∈ l, Reads W x.2) : Reads W (row b U l) := by
  induction l with
  | nil => exact seed
  | cons x l ih =>
    have g := kids x List.mem_cons_self
    have v := ih fun y hy => kids y (List.mem_cons_of_mem _ hy)
    intro s t agree
    have shifted (m : Config L) : ∀ j ∈ W, (s+m) j = (t+m) j :=
      fun j hj => congrArg (·+m j) (agree j hj)
    exact congrArg₂ (·-·) (congrArg₂ (·*·) (g s t agree) (v _ _ (shifted _)))
      (congrArg₂ (·*·) (v s t agree) (g _ _ (shifted _)))

private theorem sum_mask (M : Region L) (l : List (Config L))
    (hl : ∀ a ∈ l, maskSites a ⊆ M) : maskSites l.sum ⊆ M := by
  induction l with
  | nil => simp [maskSites]
  | cons a l ih =>
    rw [List.sum_cons]
    exact mask_add.trans (union_subset (hl a List.mem_cons_self)
      (ih fun x hx => hl x (List.mem_cons_of_mem _ hx)))

theorem out_mask {M : Region L} (b : Config L) (l : List (Config L × (Config L → ℝ)))
    (hb : maskSites b ⊆ M) (hl : ∀ x ∈ l, maskSites x.1 ⊆ M) : maskSites (out b l) ⊆ M :=
  mask_add.trans (union_subset hb (sum_mask M _ fun a ha => by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact hl x hx))

/-- **Far pieces give a zero row.** The generator `g` reads `P`, the seed and
all inner generators read `Q`, and the inner masks lie in `M`. If `P` misses
`M` and `Q` misses the mask `a` of `g`, the whole ordered row vanishes. -/
theorem row_far {P Q M : Region L} (b a : Config L) (U g : Config L → ℝ)
    (l₁ l : List (Config L × (Config L → ℝ)))
    (hg : Reads P g) (hU : Reads Q U) (hl : ∀ x ∈ l, Reads Q x.2)
    (hb : maskSites b ⊆ M) (hm : ∀ x ∈ l, maskSites x.1 ⊆ M)
    (far₁ : Disjoint P M) (far₂ : Disjoint Q (maskSites a)) (s : Config L) :
    row b U (l₁ ++ (a,g) :: l) s = 0 :=
  row_append_zero b U l₁ _ (row_cons_zero b a U g l
    (hg.shift (far₁.mono_right (out_mask b l hb hm))) ((row_reads b U l hU hl).shift far₂)) s

/-! ## Collars and intervals -/

theorem pad_mono {S W : Region L} {r R : ℕ} (sub : S ⊆ W) (le : r ≤ R) :
    pad r S ⊆ pad R W := by
  intro x hx
  obtain ⟨i,hi,near⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨i,sub hi,by simp [ball] at near ⊢; omega⟩

theorem pad_disjoint_comm {X Y : Region L} {R : ℕ} (h : Disjoint (pad R X) Y) :
    Disjoint X (pad R Y) := by
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨y,hy,near⟩ := mem_biUnion.mp hy
  exact disjoint_left.mp h (mem_biUnion.mpr ⟨x,hx,by simp [ball] at near ⊢; omega⟩) hy

theorem union_interval {A B : Region L} (hA : IsInterval A) (hB : IsInterval B) {w : Fin L}
    (wA : w ∈ A) (wB : w ∈ B) : IsInterval (A ∪ B) := by
  intro u hu v hv z hz
  obtain ⟨uz,zv⟩ := mem_Icc.mp hz
  rcases mem_union.mp hu with uA | uB <;> rcases mem_union.mp hv with vA | vB
  · exact mem_union_left _ (hA u uA v vA hz)
  · rcases le_total z w with zw | wz
    · exact mem_union_left _ (hA u uA w wA (mem_Icc.mpr ⟨uz,zw⟩))
    · exact mem_union_right _ (hB w wB v vB (mem_Icc.mpr ⟨wz,zv⟩))
  · rcases le_total z w with zw | wz
    · exact mem_union_right _ (hB u uB w wB (mem_Icc.mpr ⟨uz,zw⟩))
    · exact mem_union_left _ (hA w wA v vA (mem_Icc.mpr ⟨wz,zv⟩))
  · exact mem_union_right _ (hB u uB v vB hz)

private theorem icc_interval (x y : Fin L) : IsInterval (Icc x y) := by
  intro u hu v hv z hz
  simp only [mem_Icc] at *
  exact ⟨hu.1.trans hz.1,hz.2.trans hv.2⟩

theorem hull_subset {S T : Region L} (hT : IsInterval T) (sub : S ⊆ T) : hull S ⊆ T := by
  intro x hx
  obtain ⟨i,hi,j,hj,ix,xj⟩ := (mem_filter.mp hx).2
  exact hT i (sub hi) j (sub hj) (mem_Icc.mpr ⟨ix,xj⟩)

private theorem join_with {A B I : Region L} (hA : IsInterval A) (hB : IsInterval B)
    (hI : IsInterval I) {R : ℕ} {x y : Fin L} (hx : x ∈ A) (hy : y ∈ B)
    (xI : x ∈ I) (yI : y ∈ I) (size : I.card ≤ R+1) :
    ∃ C, IsInterval C ∧ A ∪ B ⊆ C ∧ C.card + (A ∩ B).card ≤ A.card + B.card + R := by
  have eq : A ∪ I ∪ B = (A ∪ B) ∪ I := by
    ext z
    simp only [mem_union]
    tauto
  refine ⟨A ∪ I ∪ B,union_interval (union_interval hA hI hx xI) hB
    (mem_union_right _ yI) hy,?_,?_⟩
  · intro z hz
    rcases mem_union.mp hz with h | h
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_right _ h
  · rw [eq]
    have one := card_union_add_card_inter A B
    have two := card_union_add_card_inter (A ∪ B) I
    have pos : 1 ≤ ((A ∪ B) ∩ I).card :=
      card_pos.mpr ⟨x,mem_inter.mpr ⟨mem_union_left _ hx,xI⟩⟩
    omega

/-- Two intervals at distance at most `R` sit in one interval paying at most
`R` extra sites. -/
theorem join {A B : Region L} (hA : IsInterval A) (hB : IsInterval B) {R : ℕ} {x y : Fin L}
    (hx : x ∈ A) (hy : y ∈ B) (xy : x.val ≤ y.val + R) (yx : y.val ≤ x.val + R) :
    ∃ C, IsInterval C ∧ A ∪ B ⊆ C ∧ C.card + (A ∩ B).card ≤ A.card + B.card + R := by
  rcases le_total x y with le | le
  · apply join_with hA hB (icc_interval x y) hx hy (mem_Icc.mpr ⟨le_rfl,le⟩)
      (mem_Icc.mpr ⟨le,le_rfl⟩)
    rw [Fin.card_Icc]
    omega
  · apply join_with hA hB (icc_interval y x) hx hy (mem_Icc.mpr ⟨le,le_rfl⟩)
      (mem_Icc.mpr ⟨le_rfl,le⟩)
    rw [Fin.card_Icc]
    omega

/-- **Chaining.** If, reading a list from the inside out, every piece comes
within `R` of the union of the seed and the pieces inside it, then that union
sits in an interval paying at most `R` sites per piece. -/
theorem chain {ι : Type} [DecidableEq ι] (S : ι → Region L) (V₀ : Region L) (R : ℕ)
    (hV : IsInterval V₀) (hS : ∀ i, IsInterval (S i)) (l : List ι)
    (near : ∀ l₁ i l₂, l = l₁ ++ i :: l₂ →
      ¬Disjoint (pad R (S i)) (V₀ ∪ l₂.toFinset.biUnion S)) :
    ∃ T, IsInterval T ∧ V₀ ∪ l.toFinset.biUnion S ⊆ T ∧
      T.card ≤ (V₀ ∪ l.toFinset.biUnion S).card + l.length * R := by
  induction l with
  | nil => exact ⟨V₀,hV,by simp,by simp⟩
  | cons i l ih =>
    obtain ⟨T,hT,sub,card⟩ := ih fun l₁ x l₂ eq => near (i :: l₁) x l₂ (by rw [eq]; rfl)
    obtain ⟨y,hy,hyV⟩ := not_disjoint_iff.mp (near [] i l rfl)
    obtain ⟨x,hx,close⟩ := mem_biUnion.mp hy
    simp only [ball, mem_filter, mem_univ, true_and] at close
    obtain ⟨C,hC,subC,cardC⟩ := join hT (hS i) (R := R) (sub hyV) hx (by omega) (by omega)
    have eq : V₀ ∪ (i :: l).toFinset.biUnion S = (V₀ ∪ l.toFinset.biUnion S) ∪ S i := by
      rw [List.toFinset_cons, biUnion_insert]
      ext z
      simp only [mem_union]
      tauto
    refine ⟨C,hC,?_,?_⟩
    · rw [eq]
      exact (union_subset_union sub Subset.rfl).trans subC
    · rw [eq, List.length_cons, Nat.succ_mul]
      have one := card_union_add_card_inter (V₀ ∪ l.toFinset.biUnion S) (S i)
      have two := card_le_card (inter_subset_inter sub (Subset.rfl : S i ⊆ S i))
      omega

/-! ## The bridge as a visible factor -/

/-- One installation changes the response of a gap to a spectator flip `b`
only through installed rows whose read regions meet both masks. Each term is
a mixed second difference of one installed row. -/
theorem install_gap_bridge {F : Family L} (hi : ℕ) (E : Config L → ℝ) (rows : Rows F)
    (P : F.Label → Region L) (hr : ∀ i, Reads (P i) (rows i)) (a b s : Config L) :
    gap (install F hi E rows) a (s+b) - gap (install F hi E rows) a s =
      (gap E a (s+b) - gap E a s) +
        ∑ i ∈ univ.filter (fun i => installed F hi i ∧ ¬Disjoint (P i) (maskSites a) ∧
          ¬Disjoint (P i) (maskSites b)), (gap (rows i) a (s+b) - gap (rows i) a s) := by
  have term (i : F.Label) :
      (if installed F hi i ∧ ¬Disjoint (P i) (maskSites a) ∧ ¬Disjoint (P i) (maskSites b)
        then gap (rows i) a (s+b) - gap (rows i) a s else 0) =
      (if installed F hi i then rows i (s+b) else 0) -
        (if installed F hi i then rows i (s+b+a) else 0) -
        ((if installed F hi i then rows i s else 0) -
          (if installed F hi i then rows i (s+a) else 0)) := by
    by_cases t : installed F hi i
    · by_cases da : Disjoint (P i) (maskSites a)
      · have e (x) : rows i (x+a) = rows i x := (hr i).shift da x
        simp [t, da, e]
      · by_cases db : Disjoint (P i) (maskSites b)
        · have e (x) : rows i (x+b) = rows i x := (hr i).shift db x
          simp [t, db, add_right_comm s b a, e]
        · simp [t, da, db, gap]
    · simp [t]
  rw [sum_filter, sum_congr rfl fun i _ => term i]
  simp only [gap, install, sum_sub_distrib]
  ring

/-- The physical one-child row for an arbitrary energy. -/
theorem bridged_row (E : Config L → ℝ) (a b s : Config L) (B U : Config L → ℝ)
    (hb : B (s+b) = B s) (hu : U (s+a) = U s)
    (h₁ : gap E a s ≠ 0) (h₂ : gap E a (s+b) ≠ 0) :
    row b U [(a, fun t => B t / gap E a t)] s =
      B s * U s / (gap E a s * gap E a (s+b)) * (gap E a (s+b) - gap E a s) := by
  simp only [row, out, List.map_nil, List.sum_nil, add_zero, hb, hu]
  field_simp

/-- Without a change of the divisor the one-child row vanishes, also when
the divisor itself vanishes. -/
theorem bridged_row_far (E : Config L → ℝ) (a b s : Config L) (B U : Config L → ℝ)
    (hb : B (s+b) = B s) (hu : U (s+a) = U s) (same : gap E a (s+b) = gap E a s) :
    row b U [(a, fun t => B t / gap E a t)] s = 0 := by
  simp only [row, out, List.map_nil, List.sum_nil, add_zero, hb, hu, same]
  ring

/-! ## The interval-graded run -/

private theorem radius_le' (k : ℕ) : rowRadius k ≤ 3*cut k := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k => exact Nat.mul_le_mul_left _ (cut_mono k)

private theorem unpack_length' {ι κ : Type} (p : ℕ) (w : Word ι κ p) :
    (unpack p w).2.length = p := by
  induction p with
  | zero => rfl
  | succ p ih => obtain ⟨a,v⟩ := w; exact congrArg Nat.succ (ih v)

variable (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ) (div : Division)

theorem rows_reads (k : ℕ) (i : (family L N k).Label) :
    Reads (pad (3*cut k) ((family L N k).sites i)) ((snapshot γ ω o L N div k).rows i) :=
  (reads_of_local ((locality γ ω o L N div k).1 i) ω.1).mono
    (pad_mono Subset.rfl (radius_le' k))

theorem gap_reads (k : ℕ) (a : Config L) :
    Reads (pad (3*cut k) (maskSites a)) (gap (snapshot γ ω o L N div k).energy a) :=
  reads_of_local ((locality γ ω o L N div k).2 a) ω.1

/-- Every generator of rotation `k+1` reads only the collar of its interval. -/
theorem gen_reads (k : ℕ) (i : (generators (family L N k).toFamily (cut (k+1))).Label) :
    Reads (pad (3*cut k) ((family L N k).sites i.val))
      (genRows (family L N k).toFamily (cut (k+1)) div
        (snapshot γ ω o L N div k).energy (snapshot γ ω o L N div k).rows i) := by
  intro s t agree
  have num := rows_reads γ ω o L N div k i.val s t agree
  have den := ((gap_reads γ ω o L N div k ((family L N k).flip i.val)).mono
    (pad_mono ((geometry L N k).mask i.val) le_rfl)) s t agree
  exact congrArg₂ (div _) num den

/-- **Far child, zero word.** In an ordered word of rotation `k+1`, a child
whose collar misses every mask inside it, and whose mask misses the collar
of the union of the intervals inside it, makes the word's row vanish. -/
theorem far_word (k : ℕ) (seed : (family L N k).Label)
    (l₁ l₂ : List (generators (family L N k).toFamily (cut (k+1))).Label)
    (i : (generators (family L N k).toFamily (cut (k+1))).Label)
    (far₁ : Disjoint (pad (3*cut k) ((family L N k).sites i.val))
      (maskSites ((family L N k).flip seed) ∪
        l₂.toFinset.biUnion fun i => maskSites ((family L N k).flip i.val)))
    (far₂ : Disjoint (pad (3*cut k) ((family L N k).sites seed ∪
        l₂.toFinset.biUnion fun i => (family L N k).sites i.val))
      (maskSites ((family L N k).flip i.val)))
    (s : Config L) :
    let F := family L N k
    let G := generators F.toFamily (cut (k+1))
    let X := snapshot γ ω o L N div k
    let g := genRows F.toFamily (cut (k+1)) div X.energy X.rows
    row (F.flip seed) (X.rows seed) ((l₁ ++ i :: l₂).map fun i => (G.flip i, g i)) s = 0 := by
  intro F G X g
  rw [List.map_append, List.map_cons]
  apply row_far _ _ _ _ _ _ (gen_reads γ ω o L N div k i)
    ((rows_reads γ ω o L N div k seed).mono (pad_mono subset_union_left le_rfl)) _
    subset_union_left _ far₁ far₂
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact (gen_reads γ ω o L N div k y).mono (pad_mono ((subset_biUnion_of_mem
      (fun i : G.Label => F.sites i.val) (List.mem_toFinset.mpr hy)).trans subset_union_right) le_rfl)
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact (subset_biUnion_of_mem (fun i : G.Label => maskSites (F.flip i.val))
      (List.mem_toFinset.mpr hy)).trans subset_union_right

/-- The geometric form: a child whose collar misses the union of the
intervals inside it gives a zero word. -/
theorem far_word_sites (k : ℕ) (seed : (family L N k).Label)
    (l₁ l₂ : List (generators (family L N k).toFamily (cut (k+1))).Label)
    (i : (generators (family L N k).toFamily (cut (k+1))).Label)
    (far : Disjoint (pad (3*cut k) ((family L N k).sites i.val))
      ((family L N k).sites seed ∪ l₂.toFinset.biUnion fun i => (family L N k).sites i.val))
    (s : Config L) :
    let F := family L N k
    let G := generators F.toFamily (cut (k+1))
    let X := snapshot γ ω o L N div k
    let g := genRows F.toFamily (cut (k+1)) div X.energy X.rows
    row (F.flip seed) (X.rows seed) ((l₁ ++ i :: l₂).map fun i => (G.flip i, g i)) s = 0 := by
  have geo := geometry L N k
  apply far_word γ ω o L N div k seed l₁ l₂ i _ _ s
  · apply far.mono_right (union_subset_union (geo.mask seed) _)
    intro x hx
    obtain ⟨y,hy,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨y,hy,geo.mask y.val hx⟩
  · exact (pad_disjoint_comm far).symm.mono_right (geo.mask i.val)

/-- **Hole bound.** A new key with a nonzero row at some configuration has
at most `3*cut k` charged hole sites per child, for any division. -/
theorem hole_bound (k : ℕ) (j : Fin N)
    (c : (layer (generators (family L N k).toFamily (cut (k+1))) (family L N k).toFamily
      (j.val+1)).Label) (s : Config L)
    (nz : (snapshot γ ω o L N div (k+1)).rows (Sum.inr ⟨j,c⟩) s ≠ 0) :
    let S := pieces (family L N k) (cut (k+1)) (j.val+1) c
    (hull S).card - S.card ≤ 3 * cut k * (j.val+1) := by
  intro S
  let F := family L N k
  let hi := cut (k+1)
  let G := generators F.toFamily hi
  let X := snapshot γ ω o L N div k
  let g := genRows F.toFamily hi div X.energy X.rows
  let p := j.val+1
  have geo := geometry L N k
  change layerRows G F.toFamily g
      (fun i u => weight (accepted F.toFamily hi i) p * X.rows i u) p c s ≠ 0 at nz
  rw [layerRows_eq_ordered] at nz
  obtain ⟨w,hw,nzw⟩ := exists_ne_zero_of_sum_ne_zero nz
  have rowNz := right_ne_zero_of_mul nzw
  have labels : ((unpack p w).2 : Multiset G.Label) = c.val.2 :=
    congrArg Prod.snd (mem_filter.mp hw).2
  obtain ⟨T,hT,sub,card⟩ := chain (fun i : G.Label => F.sites i.val) (F.sites c.val.1)
    (3*cut k) (geo.interval _) (fun i => geo.interval i.val) (unpack p w).2
    (fun l₁ i l₂ eq dis => rowNz (by
      rw [eq]
      exact far_word_sites γ ω o L N div k c.val.1 l₁ l₂ i dis s))
  have pieces_eq : S = F.sites c.val.1 ∪ (unpack p w).2.toFinset.biUnion
      fun i : G.Label => F.sites i.val := by
    change F.sites c.val.1 ∪ c.val.2.toFinset.biUnion (fun i : G.Label => F.sites i.val) = _
    rw [← labels]
    congr 1
  rw [← pieces_eq, unpack_length'] at card
  rw [← pieces_eq] at sub
  have := card_le_card (hull_subset hT sub)
  have comm : p * (3 * cut k) = 3 * cut k * (j.val+1) := Nat.mul_comm _ _
  omega

/-- **Degree versus order.** A new key with a nonzero row has degree at most
four times the degree of the layer key it refines, i.e. four times the sum of
the degrees of its seed and children. -/
theorem degree_bound (k : ℕ) (j : Fin N)
    (c : (layer (generators (family L N k).toFamily (cut (k+1))) (family L N k).toFamily
      (j.val+1)).Label) (s : Config L)
    (nz : (snapshot γ ω o L N div (k+1)).rows (Sum.inr ⟨j,c⟩) s ≠ 0) :
    (family L N (k+1)).degree (Sum.inr ⟨j,c⟩) ≤
      4 * (layer (generators (family L N k).toFamily (cut (k+1))) (family L N k).toFamily
        (j.val+1)).degree c := by
  have holes := hole_bound γ ω o L N div k j c s nz
  have low := layer_lower (generators (family L N k).toFamily (cut (k+1)))
    (family L N k).toFamily (fun i => lower L N k i.val) (lower L N k) (j.val+1) c
  change (layer (generators (family L N k).toFamily (cut (k+1))) (family L N k).toFamily
      (j.val+1)).degree c + ((hull (pieces (family L N k) (cut (k+1)) (j.val+1) c)).card -
      (pieces (family L N k) (cut (k+1)) (j.val+1) c).card) ≤ _
  have : 3 * cut k * (j.val+1) ≤ 3 * ((j.val+1+1) * cut k) := by nlinarith
  omega

/-! ## The bridge in the run -/

/-- **Run bridge.** Across all rotations before stage `k`, a spectator flip
outside the bare collar of `a` changes the gap only through installed rows
whose read collars meet both masks. -/
theorem run_gap_bridge (k : ℕ) (a b s : Config L)
    (sep : Disjoint (pad 1 (maskSites a)) (maskSites b)) :
    gap (snapshot γ ω o L N div k).energy a (s+b) - gap (snapshot γ ω o L N div k).energy a s =
      ∑ m ∈ range k, ∑ i ∈ univ.filter (fun i : (family L N m).Label =>
          installed (family L N m).toFamily (cut (m+1)) i ∧
          ¬Disjoint (pad (rowRadius m) ((family L N m).sites i)) (maskSites a) ∧
          ¬Disjoint (pad (rowRadius m) ((family L N m).sites i)) (maskSites b)),
        (gap ((snapshot γ ω o L N div m).rows i) a (s+b) -
          gap ((snapshot γ ω o L N div m).rows i) a s) := by
  induction k with
  | zero =>
    have base : Reads (pad 1 (maskSites a)) (gap (snapshot γ ω o L N div 0).energy a) :=
      reads_of_local ((GraphRotation.regions_valid γ 1 ω o L N 0).2 a) ω.1
    rw [base.shift sep s, sub_self, sum_range_zero]
  | succ k ih =>
    rw [sum_range_succ, ← ih]
    exact install_gap_bridge (cut (k+1)) _ _ _
      (fun i => reads_of_local ((locality γ ω o L N div k).1 i) ω.1) a b s

/-- **Bridged one-child row in the run.** With physical division at stage
`k`, the one-child row is the product of the two numerators, the inverse
endpoint divisors and the bridge sum over installed rows of all earlier
stages whose read collars meet both masks. -/
theorem run_bridged_row (k : ℕ) (a b s : Config L) (B U : Config L → ℝ)
    (sep : Disjoint (pad 1 (maskSites a)) (maskSites b))
    (hb : B (s+b) = B s) (hu : U (s+a) = U s)
    (h₁ : gap (snapshot γ ω o L N div k).energy a s ≠ 0)
    (h₂ : gap (snapshot γ ω o L N div k).energy a (s+b) ≠ 0) :
    let D := gap (snapshot γ ω o L N div k).energy a
    row b U [(a, fun t => B t / D t)] s =
      B s * U s / (D s * D (s+b)) *
        ∑ m ∈ range k, ∑ i ∈ univ.filter (fun i : (family L N m).Label =>
            installed (family L N m).toFamily (cut (m+1)) i ∧
            ¬Disjoint (pad (rowRadius m) ((family L N m).sites i)) (maskSites a) ∧
            ¬Disjoint (pad (rowRadius m) ((family L N m).sites i)) (maskSites b)),
          (gap ((snapshot γ ω o L N div m).rows i) a (s+b) -
            gap ((snapshot γ ω o L N div m).rows i) a s) := by
  intro D
  rw [← run_gap_bridge γ ω o L N div k a b s sep]
  exact bridged_row _ a b s B U hb hu h₁ h₂

end ImbrieModel.GraphRotation.IntervalGraded
