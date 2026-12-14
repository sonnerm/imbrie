import imbrie.ConnectorGradedRun
import imbrie.ConnectorGradedShellGeometry

/-! # Locality, linear reach and no unpaid separation in the connector-graded run

For every sample (no pass event is used) and every rotation `k`
(`good`):

* every label row reads only its declared interval `[left i, right i]`,
  every atom row reads only its interval, and the radius-one collar of every
  mask lies inside the label's interval (the buffer);
* **linear reach** (`Good.span`): a label whose row is not identically
  zero has `right − left + 1 ≤ 3·degree`; the same for atoms;
* **no unpaid separation** (`key_no_hole`, `no_hole`): for a new key whose
  row is nonzero somewhere, the declared interval is exactly the union of
  the seed interval and the windows of its shells. Every site of a label is
  covered by a constituent that paid for it in the degree: the seed, a
  principal, or a connector of a shell. There is no hole charge and nothing
  to charge it for.

Compare `IntervalGradedReach.linear_reach` (window `7·degree`, holes paid by
the hole charge) and `IntervalGradedBridge.hole_bound`.

The bare energy enters as the connector `none`. Its gap reads only the
radius-one collar of the mask (`bare_gap_reads`, from `regions_valid`), which
the buffer puts inside the principal interval; so bare-connector shells
vanish identically (`ConOK`, left alternative). Positive-degree connectors
must read the restored site and a mask site, which is how the shell window
is paid by connector degrees (`shell_span`).
-/

noncomputable section
open MBL Finset BoundedMBL.Interaction
open BoundedMBL (pad)
open BoundedMBL.Multiscale (Region)
namespace ImbrieModel.GraphRotation.ConnectorGraded
open IntervalGraded (Reads IsInterval row_far chain row_reads row_append_zero)
open GraphPhysicalClasses
open GraphRecursion (row out)
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {L N : ℕ}

/-! ## Small facts -/

theorem seg_interval (l r : ℕ) : IsInterval (seg l r : Region L) := by
  intro u hu v hv z hz
  have h1 := mem_seg.mp hu
  have h2 := mem_seg.mp hv
  obtain ⟨uz, zv⟩ := mem_Icc.mp hz
  have := Fin.le_iff_val_le_val.mp uz
  have := Fin.le_iff_val_le_val.mp zv
  exact mem_seg.mpr ⟨by omega, by omega⟩

theorem sub_pad (S : Region L) (r : ℕ) : S ⊆ pad r S := fun x hx =>
  mem_biUnion.mpr ⟨x, hx, by simp [ball]⟩

theorem reads_sum {ι : Type} (T : Finset ι) {W : Region L} (f : ι → Config L → ℝ)
    (h : ∀ w ∈ T, Reads W (f w)) : Reads W (fun s => ∑ w ∈ T, f w s) :=
  fun s t ag => sum_congr rfl fun w hw => h w hw s t ag

theorem reads_const (W : Region L) (v : ℝ) : Reads W (fun _ => v) := fun _ _ _ => rfl

private theorem children_size {ι : Type} [DecidableEq ι] (S : ι → Region L) (d : ι → ℕ)
    (bound : ∀ i, (S i).card ≤ d i) (m : Multiset ι) :
    (m.toFinset.biUnion S).card ≤ (m.map d).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons i m ih =>
    simp only [Multiset.toFinset_cons, biUnion_insert, Multiset.map_cons, Multiset.sum_cons]
    exact (card_union_le ..).trans (Nat.add_le_add (bound i) ih)

private theorem children_mask {ι : Type} [DecidableEq ι] (a : ι → Config L) (m : Multiset ι) :
    maskSites (m.map a).sum ⊆ m.toFinset.biUnion fun i => maskSites (a i) := by
  induction m using Multiset.induction_on with
  | empty => simp [maskSites]
  | cons i m ih =>
    simp only [Multiset.toFinset_cons, biUnion_insert, Multiset.map_cons, Multiset.sum_cons]
    exact mask_add.trans (union_subset_union Subset.rfl ih)

/-- The bare gap reads only the radius-one collar of the mask. -/
theorem bare_gap_reads (ω : Disorder) (o : ℤ) (a : Config L) :
    Reads (pad 1 (maskSites a)) (gap (bareEnergy ω o) a) :=
  IntervalGraded.reads_of_local ((regions_valid 0 1 ω o L 0 0).2 a) ω.1

/-! ## New keys, for any seed and colleague families -/

section Keys
variable (F G : Family L) (fl fr : F.Label → ℕ) (gl gr : G.Label → ℕ)

def kL (p : ℕ) (c : (layer G F p).Label) : ℕ :=
  (insert (fl c.val.1) (c.val.2.toFinset.image gl)).min' (insert_nonempty _ _)

def kR (p : ℕ) (c : (layer G F p).Label) : ℕ :=
  (insert (fr c.val.1) (c.val.2.toFinset.image gr)).max' (insert_nonempty _ _)

/-- The seed interval and the colleague windows of a key. -/
def pieceUnion (p : ℕ) (c : (layer G F p).Label) : Region L :=
  seg (fl c.val.1) (fr c.val.1) ∪ c.val.2.toFinset.biUnion fun q => seg (gl q) (gr q)

structure Pieces (b : Rows F) (g : Rows G) : Prop where
  forder : ∀ i, fl i ≤ fr i ∧ fr i < L
  gorder : ∀ q, gl q ≤ gr q ∧ gr q < L
  fmask : ∀ i, pad 1 (maskSites (F.flip i)) ⊆ seg (fl i) (fr i)
  gmask : ∀ q, pad 1 (maskSites (G.flip q)) ⊆ seg (gl q) (gr q)
  freads : ∀ i, Reads (seg (fl i) (fr i)) (b i)
  greads : ∀ q, Reads (seg (gl q) (gr q)) (g q)

variable {F G fl fr gl gr}

theorem union_sub_seg (p : ℕ) (c : (layer G F p).Label) :
    pieceUnion F G fl fr gl gr p c ⊆ seg (kL F G fl gl p c) (kR F G fr gr p c) := by
  intro j hj
  have lo := fun x (hx : x ∈ insert (fl c.val.1) (c.val.2.toFinset.image gl)) =>
    min'_le _ x hx
  have hi := fun x (hx : x ∈ insert (fr c.val.1) (c.val.2.toFinset.image gr)) =>
    le_max' _ x hx
  rcases mem_union.mp hj with h | h
  · have := mem_seg.mp h
    have a := lo _ (mem_insert_self _ _)
    have b := hi _ (mem_insert_self _ _)
    exact mem_seg.mpr ⟨a.trans this.1, this.2.trans b⟩
  · obtain ⟨q, hq, hj⟩ := mem_biUnion.mp h
    have := mem_seg.mp hj
    have a := lo _ (mem_insert_of_mem (mem_image_of_mem gl hq))
    have b := hi _ (mem_insert_of_mem (mem_image_of_mem gr hq))
    exact mem_seg.mpr ⟨a.trans this.1, this.2.trans b⟩

theorem key_order {b : Rows F} {g : Rows G} (P : Pieces F G fl fr gl gr b g) (p : ℕ)
    (c : (layer G F p).Label) :
    kL F G fl gl p c ≤ kR F G fr gr p c ∧ kR F G fr gr p c < L := by
  refine ⟨(min'_le _ _ (mem_insert_self _ _)).trans ((P.forder c.val.1).1.trans
    (le_max' _ _ (mem_insert_self _ _))), ?_⟩
  have mem := max'_mem (insert (fr c.val.1) (c.val.2.toFinset.image gr)) (insert_nonempty _ _)
  rcases mem_insert.mp mem with h | h
  · rw [kR, h]; exact (P.forder _).2
  · obtain ⟨q, _, hq⟩ := mem_image.mp h
    rw [kR, ← hq]; exact (P.gorder q).2

/-- Both ends of the key interval are sites of a piece. -/
theorem seg_sub_interval {b : Rows F} {g : Rows G} (P : Pieces F G fl fr gl gr b g)
    (p : ℕ) (c : (layer G F p).Label) {T : Region L} (hT : IsInterval T)
    (sub : pieceUnion F G fl fr gl gr p c ⊆ T) :
    seg (kL F G fl gl p c) (kR F G fr gr p c) ⊆ T := by
  have endpoint (v : ℕ) (hv : v ∈ insert (fl c.val.1) (c.val.2.toFinset.image gl) ∨
      v ∈ insert (fr c.val.1) (c.val.2.toFinset.image gr)) :
      ∃ x ∈ T, x.val = v := by
    rcases hv with hv | hv <;> rcases mem_insert.mp hv with h | h
    · have := P.forder c.val.1
      exact ⟨⟨v, by omega⟩, sub (mem_union_left _ (mem_seg.mpr (by simp only; omega))), rfl⟩
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp h
      have := P.gorder q
      exact ⟨⟨gl q, by omega⟩, sub (mem_union_right _ (mem_biUnion.mpr
        ⟨q, hq, mem_seg.mpr (by simp only; omega)⟩)), rfl⟩
    · have := P.forder c.val.1
      exact ⟨⟨v, by omega⟩, sub (mem_union_left _ (mem_seg.mpr (by simp only; omega))), rfl⟩
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp h
      have := P.gorder q
      exact ⟨⟨gr q, by omega⟩, sub (mem_union_right _ (mem_biUnion.mpr
        ⟨q, hq, mem_seg.mpr (by simp only; omega)⟩)), rfl⟩
  obtain ⟨x, hx, ex⟩ := endpoint _ (Or.inl (min'_mem _ _))
  obtain ⟨y, hy, ey⟩ := endpoint _ (Or.inr (max'_mem _ _))
  intro j hj
  have := mem_seg.mp hj
  apply hT x hx y hy
  rw [mem_Icc, Fin.le_iff_val_le_val, Fin.le_iff_val_le_val, ex, ey]
  exact this

theorem key_mask {b : Rows F} {g : Rows G} (P : Pieces F G fl fr gl gr b g) (p : ℕ)
    (c : (layer G F p).Label) :
    pad 1 (maskSites ((layer G F p).flip c)) ⊆ seg (kL F G fl gl p c) (kR F G fr gr p c) := by
  intro x hx
  obtain ⟨j, hj, near⟩ := mem_biUnion.mp hx
  apply union_sub_seg p c
  have hj' := (mask_add (a := F.flip c.val.1)).trans
    (union_subset_union Subset.rfl (children_mask G.flip c.val.2))
    (show j ∈ maskSites (F.flip c.val.1 + (c.val.2.map G.flip).sum) from hj)
  rcases mem_union.mp hj' with h | h
  · exact mem_union_left _ (P.fmask _ (mem_biUnion.mpr ⟨j, h, near⟩))
  · obtain ⟨q, hq, h⟩ := mem_biUnion.mp h
    exact mem_union_right _ (mem_biUnion.mpr ⟨q, hq, P.gmask q (mem_biUnion.mpr ⟨j, h, near⟩)⟩)

theorem key_reads {b : Rows F} {g : Rows G} (P : Pieces F G fl fr gl gr b g) (α : F.Label → ℝ)
    (p : ℕ) (c : (layer G F p).Label) :
    Reads (seg (kL F G fl gl p c) (kR F G fr gr p c))
      (layerRows G F g (fun j t => α j * b j t) p c) := by
  have sub := union_sub_seg (F := F) (G := G) (fl := fl) (fr := fr) (gl := gl) (gr := gr) p c
  have eq : layerRows G F g (fun j t => α j * b j t) p c = fun s =>
      ∑ w ∈ orderings p c.val, α c.val.1 * row (F.flip c.val.1) (b c.val.1)
        ((unpack p w).2.map fun i => (G.flip i, g i)) s :=
    funext fun s => layerRows_eq_ordered G F g b α p c s
  rw [eq]
  apply reads_sum
  intro w hw s t ag
  have labels : ((unpack p w).2 : Multiset G.Label) = c.val.2 :=
    congrArg Prod.snd (mem_filter.mp hw).2
  refine congrArg (α c.val.1 * ·) (row_reads _ _ _
    ((P.freads _).mono (subset_union_left.trans sub)) ?_ s t ag)
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  have hq' : q ∈ c.val.2.toFinset := by
    rw [Multiset.mem_toFinset, ← labels]; exact Multiset.mem_coe.mpr hq
  exact (P.greads q).mono ((subset_biUnion_of_mem _ hq').trans (subset_union_right.trans sub))

/-- A nonzero key row forces nonzero constituents and chained pieces. -/
theorem key_nonzero {b : Rows F} {g : Rows G} (P : Pieces F G fl fr gl gr b g)
    (α : F.Label → ℝ) (p : ℕ) (c : (layer G F p).Label) (s : Config L)
    (ne : layerRows G F g (fun j t => α j * b j t) p c s ≠ 0) :
    (∃ t, b c.val.1 t ≠ 0) ∧ (∀ q ∈ c.val.2, ∃ t, g q t ≠ 0) ∧
      ∃ T, IsInterval T ∧ pieceUnion F G fl fr gl gr p c ⊆ T ∧
        T.card ≤ (pieceUnion F G fl fr gl gr p c).card := by
  rw [layerRows_eq_ordered] at ne
  obtain ⟨w, hw, hne⟩ := exists_ne_zero_of_sum_ne_zero ne
  have hrow := right_ne_zero_of_mul hne
  have labels : ((unpack p w).2 : Multiset G.Label) = c.val.2 :=
    congrArg Prod.snd (mem_filter.mp hw).2
  set l := (unpack p w).2
  let f : G.Label → Config L × (Config L → ℝ) := fun i => (G.flip i, g i)
  refine ⟨?_, ?_, ?_⟩
  · by_contra hz
    simp only [ne_eq, not_exists, not_not] at hz
    apply hrow
    have := row_append_zero (F.flip c.val.1) (b c.val.1) (l.map f) [] (fun t => hz t) s
    rwa [List.append_nil] at this
  · intro q hq
    by_contra hz
    simp only [ne_eq, not_exists, not_not] at hz
    have ql : q ∈ l := Multiset.mem_coe.mp (labels ▸ hq)
    obtain ⟨l₁, l₂, eq⟩ := List.append_of_mem ql
    apply hrow
    change row _ _ (l.map f) s = 0
    rw [eq, List.map_append, List.map_cons]
    exact row_append_zero _ _ _ _ (fun t => by simp [row, f, hz]) s
  · let S : G.Label → Region L := fun q => seg (gl q) (gr q)
    let V₀ : Region L := seg (fl c.val.1) (fr c.val.1)
    have toF : l.toFinset = c.val.2.toFinset := by
      rw [← labels]
      simp
    obtain ⟨T, hT, sub, card⟩ := chain S V₀ 0 (seg_interval _ _) (fun _ => seg_interval _ _) l
      (by
        intro l₁ q l₂ eq hd
        let Q := V₀ ∪ l₂.toFinset.biUnion S
        have dis : Disjoint (S q) Q := hd.mono_left (sub_pad _ 0)
        have inQ (q' : G.Label) (hq' : q' ∈ l₂) : S q' ⊆ Q :=
          (subset_biUnion_of_mem S (List.mem_toFinset.mpr hq')).trans subset_union_right
        apply hrow
        change row _ _ (l.map f) s = 0
        rw [eq, List.map_append, List.map_cons]
        refine row_far (P := S q) (Q := Q) (M := Q) _ _ _ _ _ _ (P.greads q)
          ((P.freads _).mono subset_union_left) ?_
          (((sub_pad _ 1).trans (P.fmask _)).trans subset_union_left) ?_ dis
          (dis.symm.mono_right ((sub_pad _ 1).trans (P.gmask q))) s
        · intro x hx
          obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hx
          exact (P.greads q').mono (inQ q' hq')
        · intro x hx
          obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hx
          exact ((sub_pad _ 1).trans (P.gmask q')).trans (inQ q' hq'))
    refine ⟨T, hT, ?_, ?_⟩
    · change V₀ ∪ c.val.2.toFinset.biUnion S ⊆ T
      rwa [← toF]
    · change T.card ≤ (V₀ ∪ c.val.2.toFinset.biUnion S).card
      rw [← toF]
      simpa using card

/-- **Linear reach and no hole for a new key.** If its row is nonzero
somewhere, the key interval is the union of its pieces and has at most three
sites per unit of degree. -/
theorem key_span {b : Rows F} {g : Rows G} (P : Pieces F G fl fr gl gr b g)
    (fspan : ∀ i, (∃ t, b i t ≠ 0) → fr i + 1 ≤ fl i + 3 * F.degree i)
    (gspan : ∀ q, (∃ t, g q t ≠ 0) → gr q + 1 ≤ gl q + 3 * G.degree q)
    (α : F.Label → ℝ) (p : ℕ) (c : (layer G F p).Label) (s : Config L)
    (ne : layerRows G F g (fun j t => α j * b j t) p c s ≠ 0) :
    seg (kL F G fl gl p c) (kR F G fr gr p c) = pieceUnion F G fl fr gl gr p c ∧
      kR F G fr gr p c + 1 ≤ kL F G fl gl p c + 3 * (layer G F p).degree c := by
  obtain ⟨hb, hg, T, hT, sub, card⟩ := key_nonzero P α p c s ne
  have segT := seg_sub_interval P p c hT sub
  have U := union_sub_seg (F := F) (G := G) (fl := fl) (fr := fr) (gl := gl) (gr := gr) p c
  have TU : T = pieceUnion F G fl fr gl gr p c := (eq_of_subset_of_card_le sub card).symm
  refine ⟨Subset.antisymm (TU ▸ segT) U, ?_⟩
  obtain ⟨o1, o2⟩ := key_order P p c
  have c1 := seg_card_ge (L := L) (l := kL F G fl gl p c) o2
  have c2 := card_le_card segT
  have c3 : (pieceUnion F G fl fr gl gr p c).card ≤
      (fr c.val.1 + 1 - fl c.val.1) + (c.val.2.map fun q => gr q + 1 - gl q).sum :=
    (card_union_le _ _).trans (Nat.add_le_add (seg_card_le _ _)
      (children_size _ _ (fun q => seg_card_le _ _) _))
  have c4 : (c.val.2.map fun q => gr q + 1 - gl q).sum ≤
      (c.val.2.map fun q => 3 * G.degree q).sum :=
    Multiset.sum_map_le_sum_map _ _ fun q hq => by
      have := gspan q (hg q hq); omega
  rw [Multiset.sum_map_mul_left] at c4
  have c5 := fspan _ hb
  change _ ≤ _ + 3 * (F.degree c.val.1 + (c.val.2.map G.degree).sum)
  have := TU ▸ c2
  omega

end Keys

/-! ## The invariant of the run -/

/-- Everything the structural theorems carry from one rotation to the next. -/
structure Good (ω : Disorder) (o : ℤ) (F : CFamily L) (X : CState F N) : Prop where
  bare : X.bare = bareEnergy ω o
  order : ∀ i, F.left i ≤ F.right i ∧ F.right i < L
  buffer : ∀ i, pad 1 (maskSites (F.flip i)) ⊆ seg (F.left i) (F.right i)
  reads : ∀ i, Reads (seg (F.left i) (F.right i)) (X.rows i)
  span : ∀ i, (∃ t, X.rows i t ≠ 0) → F.right i + 1 ≤ F.left i + 3 * F.degree i
  atomReads : ∀ Y, Reads (seg (F.atomLeft Y) (F.atomRight Y)) (X.atomRows Y)
  atomSpan : ∀ Y, (∃ t, X.atomRows Y t ≠ 0) →
    F.atomRight Y + 1 ≤ F.atomLeft Y + 3 * F.atoms.degree Y

def conLeft (F : CFamily L) : Con F → ℕ
  | none => 0
  | some Y => F.atomLeft Y

def conRight (F : CFamily L) : Con F → ℕ
  | none => 0
  | some Y => F.atomRight Y

section Step
variable {ω : Disorder} {o : ℤ} {F : CFamily L} {X : CState F N}

theorem con_ok (hG : Good ω o F X) (hi : ℕ) (i : Principal F hi) (c : Con F) :
    ConOK X.con (F.flip i.val) (F.left i.val) (F.right i.val) (conDeg F) (conLeft F)
      (conRight F) c := by
  rcases c with _ | Y
  · left
    change Reads _ (gap X.bare _)
    rw [hG.bare]
    exact (bare_gap_reads ω o _).mono (hG.buffer i.val)
  · exact Or.inr ⟨hG.atomReads Y, hG.atomSpan Y⟩

theorem window_in {m n l₀ r₀ : ℕ} {C : Type} (σ : ShellIdx C m n) (hm : m ≤ l₀) :
    (σ.window l₀ r₀).1 ≤ l₀ ∧ r₀ ≤ (σ.window l₀ r₀).2 := by
  rcases σ with _ | ⟨x, _⟩ | ⟨k, _⟩ | ⟨x, k, _⟩ | ⟨x, k, _, _⟩ | ⟨x, k, _, _⟩ <;>
    simp only [ShellIdx.window] <;> (try have := x.isLt) <;> omega

/-- The shells of a good state are good pieces. -/
theorem shells_pieces (hG : Good ω o F X) (hi : ℕ) :
    Pieces F.toFamily (shells F hi) F.left F.right (shellLeft F hi) (shellRight F hi)
      X.rows (shellRows F hi X) where
  forder := hG.order
  gorder := by
    rintro ⟨i, σ⟩
    obtain ⟨o1, o2⟩ := hG.order i.val
    unfold shellLeft shellRight
    rcases σ with _ | ⟨x, _⟩ | ⟨k, _⟩ | ⟨x, k, _⟩ | ⟨x, k, _, _⟩ | ⟨x, k, _, _⟩ <;>
      simp only [ShellIdx.window] <;> (try have := x.isLt) <;> (try have := k.isLt) <;>
      omega
  fmask := hG.buffer
  gmask p := by
    have w := window_in (r₀ := F.right p.1.val) p.2 le_rfl
    refine (hG.buffer p.1.val).trans fun j hj => ?_
    have := mem_seg.mp hj
    exact mem_seg.mpr ⟨by unfold shellLeft; omega, by unfold shellRight; omega⟩
  freads := hG.reads
  greads p := shell_reads _ _ _ _ _ (hG.reads p.1.val) p.2 le_rfl

theorem shells_span (hG : Good ω o F X) (hi : ℕ) (p : (shells F hi).Label)
    (ne : ∃ t, shellRows F hi X p t ≠ 0) :
    shellRight F hi p + 1 ≤ shellLeft F hi p + 3 * (shells F hi).degree p := by
  obtain ⟨t, ht⟩ := ne
  have mask : maskSites (F.flip p.1.val) ⊆ seg (F.left p.1.val) (F.right p.1.val) :=
    (sub_pad _ 1).trans (hG.buffer _)
  exact shell_span X.con (F.flip p.1.val) (X.rows p.1.val) _ _ (conDeg F) (conLeft F)
    (conRight F) (con_ok hG hi p.1) mask (F.degree p.1.val) t
    (fun hn => hG.span _ ⟨t, hn⟩) p.2 le_rfl ht

theorem good_step (hG : Good ω o F X) (lo hi : ℕ) (pos : 1 ≤ lo) (h : Lower F.toFamily lo) :
    Good ω o (cnext F hi N) (cadvance F lo hi pos h X) where
  bare := hG.bare
  order
    | .inl i => hG.order i.val
    | .inr ⟨_, c⟩ => key_order (shells_pieces hG hi) _ c
  buffer
    | .inl i => hG.buffer i.val
    | .inr ⟨_, c⟩ => key_mask (shells_pieces hG hi) _ c
  reads
    | .inl i => hG.reads i.val
    | .inr ⟨j, c⟩ => key_reads (shells_pieces hG hi)
        (fun i => weight (accepted F.toFamily hi i) (j.val+1)) _ c
  span
    | .inl i, ne => hG.span i.val ne
    | .inr ⟨j, c⟩, ⟨s, ne⟩ => (key_span (shells_pieces hG hi) hG.span (shells_span hG hi)
        (fun i => weight (accepted F.toFamily hi i) (j.val+1)) _ c s ne).2
  atomReads
    | .inl Y => hG.atomReads Y
    | .inr i => hG.reads i.val
  atomSpan
    | .inl Y, ne => hG.atomSpan Y ne
    | .inr i, ne => hG.span i.val ne

end Step

theorem good_initial (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ) :
    Good ω o (cinitialFamily L) (cinitial γ ω o L N) where
  bare := rfl
  order i := by
    change i.val - 1 ≤ min (i.val+1) (L-1) ∧ min (i.val+1) (L-1) < L
    have := i.isLt
    omega
  buffer i := by
    intro x hx
    obtain ⟨j, hj, near⟩ := mem_biUnion.mp hx
    have ji : j = i := by
      by_contra ne
      exact (mem_filter.mp hj).2 (Pi.single_eq_of_ne ne _)
    subst ji
    simp only [ball, mem_filter, mem_univ, true_and] at near
    have := x.isLt
    change x ∈ (seg (j.val - 1) (min (j.val+1) (L-1)) : Region L)
    exact mem_seg.mpr ⟨by omega, by omega⟩
  reads i := reads_const _ _
  span i _ := by
    change min (i.val+1) (L-1) + 1 ≤ i.val - 1 + 3 * 1
    omega
  atomReads Y := Empty.elim Y
  atomSpan Y := Empty.elim Y

/-- **The invariant holds at every rotation, for every sample.** -/
theorem good (γ : ℝ) (ω : Disorder) (o : ℤ) (L N k : ℕ) :
    Good ω o (cfamily L N k) (csnapshot γ ω o L N k) := by
  induction k with
  | zero => exact good_initial γ ω o L N
  | succ k ih => exact good_step ih _ _ (cut_pos k) (clower L N k)

/-- **Linear reach.** At every rotation and every sample, a label whose row
is not identically zero has an interval of at most three sites per unit of
degree. -/
theorem linear_reach (γ : ℝ) (ω : Disorder) (o : ℤ) (L N k : ℕ)
    (i : (cfamily L N k).Label) (ne : ∃ t, (csnapshot γ ω o L N k).rows i t ≠ 0) :
    (cfamily L N k).right i + 1 ≤ (cfamily L N k).left i + 3 * (cfamily L N k).degree i :=
  (good γ ω o L N k).span i ne

/-- **No unpaid separation.** A new key of rotation `k+1` whose row is
nonzero somewhere has as its interval exactly the union of its seed's
interval and its shells' windows, and the shell windows are themselves paid
(`shell_span`): at most three sites per unit of principal plus connector
degree. -/
theorem no_hole (γ : ℝ) (ω : Disorder) (o : ℤ) (L N k : ℕ) (j : Fin N)
    (c : (layer (shells (cfamily L N k) (cut (k+1))) (cfamily L N k).toFamily (j.val+1)).Label)
    (s : Config L) (ne : (csnapshot γ ω o L N (k+1)).rows (.inr ⟨j, c⟩) s ≠ 0) :
    let F := cfamily L N k
    seg ((cfamily L N (k+1)).left (.inr ⟨j, c⟩)) ((cfamily L N (k+1)).right (.inr ⟨j, c⟩)) =
      (seg (F.left c.val.1) (F.right c.val.1) ∪
        c.val.2.toFinset.biUnion fun q => seg (shellLeft F (cut (k+1)) q)
          (shellRight F (cut (k+1)) q) : Region L) := by
  intro F
  have hG := good γ ω o L N k
  exact (key_span (shells_pieces hG (cut (k+1))) hG.span (shells_span hG (cut (k+1)))
    (fun i => weight (accepted F.toFamily (cut (k+1)) i) (j.val+1)) _ c s ne).1

end ImbrieModel.GraphRotation.ConnectorGraded
