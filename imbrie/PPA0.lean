import imbrie.PPDefs
import imbrie.PPLemmas

/-!
# PPA0: sanity lemmas about the definitions (not in 5.4; helpers the workers need)

These tie the arithmetic definitions of `PPDefs` (`qcountZ`, `snap`, `preimage`, `gap`) to their
set-theoretic meaning.  Frozen statements, `sorry`.  The ones about `UnionOfCells` of `snap` and
`preimage` are proved in `PPLemmas.lean`.
-/

namespace PP

/-- The cell (as a pair of ends) containing the site `x` in the partition given by the stored
cells; a site in no stored cell is its own cell. -/
def cellIdx (cells : List Iv) (x : ℤ) : ℤ × ℤ :=
  match cells.find? (fun c => decide (c.lo ≤ x ∧ x ≤ c.hi)) with
  | some c => (c.lo, c.hi)
  | none => (x, x)

namespace A0

/-- Equality of intervals from equality of ends. -/
theorem iv_ext {c d : Iv} (h1 : c.lo = d.lo) (h2 : c.hi = d.hi) : c = d := by
  cases c; cases d; simp_all

theorem cellIdx_of_mem {cells : List Iv} (hd : cells.Pairwise (fun c c' => ¬ c.Meets c'))
    {c : Iv} (hc : c ∈ cells) {x : ℤ} (hx : c.lo ≤ x ∧ x ≤ c.hi) :
    cellIdx cells x = (c.lo, c.hi) := by
  unfold cellIdx
  split
  · rename_i c' h
    have hm := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    simp only [decide_eq_true_eq] at hp
    have := disj_of_mem hd hm hc ⟨by omega, by omega⟩
    subst this
    rfl
  · rename_i h
    have := List.find?_eq_none.mp h c hc
    simp only [decide_eq_true_eq] at this
    exact absurd hx this

theorem cellIdx_of_not_mem {cells : List Iv} {x : ℤ}
    (h : ∀ c ∈ cells, ¬ (c.lo ≤ x ∧ x ≤ c.hi)) : cellIdx cells x = (x, x) := by
  unfold cellIdx
  split
  · rename_i c hc
    have hm := List.mem_of_find?_eq_some hc
    have hp := List.find?_some hc
    simp only [decide_eq_true_eq] at hp
    exact absurd hp (h c hm)
  · rfl

theorem cellIdx_eq_iff {cells : List Iv} (hd : cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (x y : ℤ) : cellIdx cells x = cellIdx cells y ↔
      x = y ∨ ∃ c ∈ cells, (c.lo ≤ x ∧ x ≤ c.hi) ∧ (c.lo ≤ y ∧ y ≤ c.hi) := by
  constructor
  · intro h
    by_cases hx : ∃ c ∈ cells, c.lo ≤ x ∧ x ≤ c.hi
    · obtain ⟨c, hc, hxc⟩ := hx
      rw [cellIdx_of_mem hd hc hxc] at h
      by_cases hy : ∃ c' ∈ cells, c'.lo ≤ y ∧ y ≤ c'.hi
      · obtain ⟨c', hc', hyc⟩ := hy
        rw [cellIdx_of_mem hd hc' hyc] at h
        have h1 : c.lo = c'.lo := congrArg Prod.fst h
        have h2 : c.hi = c'.hi := congrArg Prod.snd h
        have := iv_ext h1 h2
        subst this
        exact Or.inr ⟨c, hc, hxc, hyc⟩
      · have hy' : ∀ c' ∈ cells, ¬ (c'.lo ≤ y ∧ y ≤ c'.hi) := fun c' hc' hh => hy ⟨c', hc', hh⟩
        rw [cellIdx_of_not_mem hy'] at h
        have h1 : c.lo = y := congrArg Prod.fst h
        have h2 : c.hi = y := congrArg Prod.snd h
        exact absurd ⟨by omega, by omega⟩ (hy' c hc)
    · have hx' : ∀ c ∈ cells, ¬ (c.lo ≤ x ∧ x ≤ c.hi) := fun c hc hh => hx ⟨c, hc, hh⟩
      rw [cellIdx_of_not_mem hx'] at h
      by_cases hy : ∃ c' ∈ cells, c'.lo ≤ y ∧ y ≤ c'.hi
      · obtain ⟨c', hc', hyc⟩ := hy
        rw [cellIdx_of_mem hd hc' hyc] at h
        have h1 : x = c'.lo := congrArg Prod.fst h
        have h2 : x = c'.hi := congrArg Prod.snd h
        exact absurd ⟨by omega, by omega⟩ (hx' c' hc')
      · have hy' : ∀ c' ∈ cells, ¬ (c'.lo ≤ y ∧ y ≤ c'.hi) := fun c' hc' hh => hy ⟨c', hc', hh⟩
        rw [cellIdx_of_not_mem hy'] at h
        exact Or.inl (congrArg Prod.fst h)
  · rintro (rfl | ⟨c, hc, hxc, hyc⟩)
    · rfl
    · rw [cellIdx_of_mem hd hc hxc, cellIdx_of_mem hd hc hyc]

/-- The term of the cell `c` in `qcountZ`. -/
def tz (lo hi : ℤ) (c : Iv) : ℤ :=
  if 0 < min c.hi hi - max c.lo lo + 1 then min c.hi hi - max c.lo lo else 0

/-- The sum in `qcountZ`. -/
def SZ (cells : List Iv) (lo hi : ℤ) : ℤ := (cells.map (tz lo hi)).sum

theorem qcountZ_eq (cells : List Iv) (lo hi : ℤ) :
    qcountZ cells lo hi = (((hi - lo + 1).toNat : ℤ) - SZ cells lo hi).toNat := rfl

theorem tz_nonpos (lo hi : ℤ) (c : Iv) (h : hi < lo) : tz lo hi c = 0 := by
  unfold tz
  split_ifs <;> omega

theorem SZ_nonpos (cells : List Iv) (lo hi : ℤ) (h : hi < lo) : SZ cells lo hi = 0 := by
  unfold SZ
  rw [List.map_congr_left (fun c _ => tz_nonpos lo hi c h)]
  simp

theorem tz_point (h : ℤ) (c : Iv) : tz h h c = 0 := by
  unfold tz
  split_ifs <;> omega

theorem SZ_point (cells : List Iv) (h : ℤ) : SZ cells h h = 0 := by
  unfold SZ
  rw [List.map_congr_left (fun c _ => tz_point h c)]
  simp

theorem tz_split (lo hi m : ℤ) (h1 : lo ≤ m + 1) (h2 : m ≤ hi) (c : Iv) :
    tz lo hi c = tz lo m c + tz (m + 1) hi c +
      (if lo ≤ m ∧ m + 1 ≤ hi ∧ c.lo ≤ m ∧ m + 1 ≤ c.hi then 1 else 0) := by
  unfold tz
  split_ifs <;> omega

theorem sum_ite_none {α : Type*} (l : List α) (f : α → ℤ) (p : α → Prop) [DecidablePred p]
    (h : ∀ a ∈ l, ¬ p a) : (l.map (fun x => if p x then f x else 0)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    simp only [h x List.mem_cons_self, ↓reduceIte]
    rw [ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    rfl

theorem sum_ite_single {α : Type*} (l : List α) (f : α → ℤ) (p : α → Prop) [DecidablePred p]
    (hp : l.Pairwise (fun a b => ¬ (p a ∧ p b))) (a : α) (ha : a ∈ l) (pa : p a) :
    (l.map (fun x => if p x then f x else 0)).sum = f a := by
  induction l with
  | nil => exact absurd ha (by simp)
  | cons x xs ih =>
    rw [List.pairwise_cons] at hp
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · simp only [pa, ↓reduceIte]
      rw [sum_ite_none xs f p (fun b hb pb => hp.1 b hb ⟨pa, pb⟩)]
      simp
    · have hpx : ¬ p x := fun px => hp.1 a ha' ⟨px, pa⟩
      simp only [hpx, ↓reduceIte]
      rw [ih hp.2 ha']
      simp

theorem pw_single {cells : List Iv} (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) (c : Iv) :
    cells.Pairwise (fun a b => ¬ (a = c ∧ b = c)) :=
  hd.imp (fun {a b} hn hh => hn ⟨by rw [hh.1, hh.2]; exact c.le, by rw [hh.1, hh.2]; exact c.le⟩)

theorem SZ_split {cells : List Iv} (hd : cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (lo hi m : ℤ) (h1 : lo ≤ m + 1) (h2 : m ≤ hi) :
    SZ cells lo hi = SZ cells lo m + SZ cells (m + 1) hi +
      (if ∃ c ∈ cells, (lo ≤ m ∧ m + 1 ≤ hi ∧ c.lo ≤ m ∧ m + 1 ≤ c.hi) then 1 else 0) := by
  unfold SZ
  rw [List.map_congr_left (fun c _ => tz_split lo hi m h1 h2 c), List.sum_map_add,
    List.sum_map_add]
  congr 1
  by_cases hex : ∃ c ∈ cells, (lo ≤ m ∧ m + 1 ≤ hi ∧ c.lo ≤ m ∧ m + 1 ≤ c.hi)
  · obtain ⟨c, hc, hpc⟩ := hex
    simp only [show ∃ c ∈ cells, (lo ≤ m ∧ m + 1 ≤ hi ∧ c.lo ≤ m ∧ m + 1 ≤ c.hi) from
      ⟨c, hc, hpc⟩, ↓reduceIte]
    have := sum_ite_single cells (fun _ => (1 : ℤ))
      (fun c => lo ≤ m ∧ m + 1 ≤ hi ∧ c.lo ≤ m ∧ m + 1 ≤ c.hi)
      (hd.imp (fun {a b} hn hh => hn ⟨by omega, by omega⟩)) c hc hpc
    exact this
  · simp only [hex, ↓reduceIte]
    exact sum_ite_none cells (fun _ => (1 : ℤ))
      (fun c => lo ≤ m ∧ m + 1 ≤ hi ∧ c.lo ≤ m ∧ m + 1 ≤ c.hi)
      (fun c hc hh => hex ⟨c, hc, hh⟩)

theorem card_step {cells : List Iv} (hd : cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (lo hi : ℤ) (hh : lo - 1 ≤ hi)
    (ih : (((Finset.Icc lo hi).image (cellIdx cells)).card : ℤ) =
        ((hi - lo + 1).toNat : ℤ) - SZ cells lo hi) :
    (((Finset.Icc lo (hi + 1)).image (cellIdx cells)).card : ℤ) =
        ((hi + 1 - lo + 1).toNat : ℤ) - SZ cells lo (hi + 1) := by
  have e : Finset.Icc lo (hi + 1) = insert (hi + 1) (Finset.Icc lo hi) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have e3 : (hi + 1 - lo + 1).toNat = (hi - lo + 1).toNat + 1 := by omega
  rw [e, Finset.image_insert, e3, SZ_split hd lo (hi + 1) hi (by omega) (by omega), SZ_point]
  by_cases hmem : cellIdx cells (hi + 1) ∈ (Finset.Icc lo hi).image (cellIdx cells)
  · rw [Finset.insert_eq_of_mem hmem, ih]
    have hex : ∃ c ∈ cells, (lo ≤ hi ∧ hi + 1 ≤ hi + 1 ∧ c.lo ≤ hi ∧ hi + 1 ≤ c.hi) := by
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hmem
      rw [Finset.mem_Icc] at hx
      rcases (cellIdx_eq_iff hd x (hi + 1)).mp hxe with h | ⟨c, hc, h1, h2⟩
      · omega
      · exact ⟨c, hc, by omega, le_rfl, by omega, by omega⟩
    simp only [hex, ↓reduceIte]
    push_cast
    ring
  · rw [Finset.card_insert_of_notMem hmem]
    have hnex : ¬ ∃ c ∈ cells, (lo ≤ hi ∧ hi + 1 ≤ hi + 1 ∧ c.lo ≤ hi ∧ hi + 1 ≤ c.hi) := by
      rintro ⟨c, hc, h1, h2, h3, h4⟩
      apply hmem
      refine Finset.mem_image.mpr ⟨hi, Finset.mem_Icc.mpr ⟨h1, le_rfl⟩, ?_⟩
      exact (cellIdx_eq_iff hd hi (hi + 1)).mpr (Or.inr ⟨c, hc, ⟨h3, by omega⟩, ⟨by omega, h4⟩⟩)
    simp only [hnex, ↓reduceIte]
    push_cast
    rw [ih]
    ring

theorem card_eq {cells : List Iv} (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) (lo : ℤ) :
    ∀ hi : ℤ, lo - 1 ≤ hi →
      (((Finset.Icc lo hi).image (cellIdx cells)).card : ℤ) =
        ((hi - lo + 1).toNat : ℤ) - SZ cells lo hi := by
  intro hi hh
  obtain ⟨n, hn⟩ : ∃ n : ℕ, hi = lo - 1 + n := ⟨(hi - (lo - 1)).toNat, by omega⟩
  subst hn
  induction n with
  | zero =>
    have e : Finset.Icc lo (lo - 1 + ((0 : ℕ) : ℤ)) = ∅ := Finset.Icc_eq_empty (by omega)
    have e2 : (lo - 1 + ((0 : ℕ) : ℤ) - lo + 1).toNat = 0 := by omega
    rw [e, SZ_nonpos _ _ _ (by omega), e2]
    simp
  | succ n ih =>
    have e : lo - 1 + ((n + 1 : ℕ) : ℤ) = (lo - 1 + (n : ℤ)) + 1 := by push_cast; ring
    rw [e]
    exact card_step hd lo _ (by omega) (ih (by omega))

theorem qZ_int {cells : List Iv} (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) (lo hi : ℤ) :
    (qcountZ cells lo hi : ℤ) = ((hi - lo + 1).toNat : ℤ) - SZ cells lo hi := by
  by_cases h : hi < lo
  · rw [qcountZ_eq, SZ_nonpos _ _ _ h]
    have : (hi - lo + 1).toNat = 0 := by omega
    rw [this]
    simp
  · have := card_eq hd lo hi (by omega)
    rw [qcountZ_eq, ← this]
    simp

theorem qcountZ_card {cells : List Iv} (hd : cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (lo hi : ℤ) : qcountZ cells lo hi = ((Finset.Icc lo hi).image (cellIdx cells)).card := by
  have h := qZ_int hd lo hi
  by_cases hh : hi < lo
  · rw [Finset.Icc_eq_empty (by omega)]
    have : (hi - lo + 1).toNat = 0 := by omega
    rw [SZ_nonpos _ _ _ hh, this] at h
    simp at h
    simpa using h
  · have := card_eq hd lo hi (by omega)
    omega

theorem q_snap {cells : List Iv} (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) (I : Iv) :
    qcountZ cells (snap cells I).lo (snap cells I).hi = qcountZ cells I.lo I.hi := by
  rw [qcountZ_card hd, qcountZ_card hd]
  congr 1
  obtain ⟨_, hsub1, hsub2⟩ := unionOfCells_snap cells hd I
  apply Finset.Subset.antisymm
  · intro e he
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp he
    rw [Finset.mem_Icc] at hx
    refine Finset.mem_image.mpr ?_
    have hIle := I.le
    set m := cells.filter (fun c => decide (c.Meets I)) with hm
    have hmem : ∀ c, c ∈ m ↔ c ∈ cells ∧ c.Meets I := by
      intro c; simp [hm]
    obtain ⟨L1, L2⟩ := foldl_min_spec m I.lo
    obtain ⟨H1, H2⟩ := foldl_max_spec m I.hi
    have hL : (snap cells I).lo = m.foldl (fun m c => min m c.lo) I.lo := rfl
    have hH : (snap cells I).hi = m.foldl (fun m c => max m c.hi) I.hi := rfl
    by_cases h1 : x < I.lo
    · rcases L2 with h2 | ⟨c, hc, h2⟩
      · omega
      · obtain ⟨hc1, hc2⟩ := (hmem c).1 hc
        unfold Iv.Meets at hc2
        refine ⟨I.lo, Finset.mem_Icc.mpr ⟨le_rfl, hIle⟩, ?_⟩
        rw [← hxe]
        symm
        exact (cellIdx_eq_iff hd x I.lo).mpr (Or.inr ⟨c, hc1, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
    · by_cases h3 : I.hi < x
      · rcases H2 with h2 | ⟨c, hc, h2⟩
        · omega
        · obtain ⟨hc1, hc2⟩ := (hmem c).1 hc
          unfold Iv.Meets at hc2
          refine ⟨I.hi, Finset.mem_Icc.mpr ⟨hIle, le_rfl⟩, ?_⟩
          rw [← hxe]
          symm
          exact (cellIdx_eq_iff hd x I.hi).mpr (Or.inr ⟨c, hc1, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
      · exact ⟨x, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hxe⟩
  · exact Finset.image_subset_image (Finset.Icc_subset_Icc hsub1 hsub2)

theorem q_stepR {cells : List Iv} (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) (lo h : ℤ)
    (hlo : lo ≤ h) (hg : GoodZ cells lo h) :
    qcountZ cells lo (stepR cells h) = qcountZ cells lo h + 1 := by
  have hgt := stepR_gt cells h
  have hs := SZ_split hd lo (stepR cells h) h (by omega) (by omega)
  have hnex : ¬ ∃ c ∈ cells, (lo ≤ h ∧ h + 1 ≤ stepR cells h ∧ c.lo ≤ h ∧ h + 1 ≤ c.hi) := by
    rintro ⟨c, hc, h1, h2, h3, h4⟩
    have := hg c hc ⟨h3, by have := c.le; omega⟩
    omega
  simp only [hnex, ↓reduceIte] at hs
  have hS : SZ cells (h + 1) (stepR cells h) = stepR cells h - h - 1 := by
    unfold stepR
    split
    · rename_i c hc
      have hm := List.mem_of_find?_eq_some hc
      have hp := List.find?_some hc
      simp only [decide_eq_true_eq] at hp
      have hcl : c.lo = h + 1 := by
        by_contra hne
        have := hg c hm ⟨by omega, by have := c.le; omega⟩
        omega
      unfold SZ
      rw [List.map_congr_left (g := fun d => if d = c then tz (h + 1) c.hi d else 0)]
      · rw [sum_ite_single cells (tz (h + 1) c.hi) (fun d => d = c) (pw_single hd c) c hm rfl]
        unfold tz
        split_ifs <;> omega
      · intro d hdm
        by_cases hdc : d = c
        · simp [hdc]
        · simp only [hdc, ↓reduceIte]
          have hnm : ¬ d.Meets c := fun hmt => hdc (disj_of_mem hd hdm hm hmt)
          unfold Iv.Meets at hnm
          unfold tz
          split_ifs <;> omega
    · rw [SZ_point]
      omega
  have e1 := qZ_int hd lo (stepR cells h)
  have e2 := qZ_int hd lo h
  omega

theorem q_stepL {cells : List Iv} (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) (l hi : ℤ)
    (hl : l ≤ hi) (hg : GoodZ cells l hi) :
    qcountZ cells (stepL cells l) hi = qcountZ cells l hi + 1 := by
  have hlt := stepL_lt cells l
  have hs := SZ_split hd (stepL cells l) hi (l - 1) (by omega) (by omega)
  have hnex : ¬ ∃ c ∈ cells, (stepL cells l ≤ l - 1 ∧ l - 1 + 1 ≤ hi ∧ c.lo ≤ l - 1 ∧
      l - 1 + 1 ≤ c.hi) := by
    rintro ⟨c, hc, h1, h2, h3, h4⟩
    have := hg c hc ⟨by have := c.le; omega, by omega⟩
    omega
  simp only [hnex, ↓reduceIte] at hs
  have hS : SZ cells (stepL cells l) (l - 1) = l - 1 - stepL cells l := by
    unfold stepL
    split
    · rename_i c hc
      have hm := List.mem_of_find?_eq_some hc
      have hp := List.find?_some hc
      simp only [decide_eq_true_eq] at hp
      have hch : c.hi = l - 1 := by
        by_contra hne
        have := hg c hm ⟨by have := c.le; omega, by omega⟩
        omega
      unfold SZ
      rw [List.map_congr_left (g := fun d => if d = c then tz c.lo (l - 1) d else 0)]
      · rw [sum_ite_single cells (tz c.lo (l - 1)) (fun d => d = c) (pw_single hd c) c hm rfl]
        unfold tz
        split_ifs <;> omega
      · intro d hdm
        by_cases hdc : d = c
        · simp [hdc]
        · simp only [hdc, ↓reduceIte]
          have hnm : ¬ d.Meets c := fun hmt => hdc (disj_of_mem hd hdm hm hmt)
          unfold Iv.Meets at hnm
          unfold tz
          split_ifs <;> omega
    · rw [SZ_point]
      omega
  have e1 := qZ_int hd (stepL cells l) hi
  have e2 := qZ_int hd l hi
  have e3 : l - 1 + 1 = l := by omega
  rw [e3] at hs
  omega

theorem q_iterR {cells : List Iv} (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) (lo : ℤ)
    (n : ℕ) : ∀ h, lo ≤ h → GoodZ cells lo h →
      qcountZ cells lo (iterR cells n h) = qcountZ cells lo h + n := by
  induction n with
  | zero => intro h _ _; simp [iterR]
  | succ n ih =>
    intro h hlo hg
    have h1 := stepR_gt cells h
    show qcountZ cells lo (iterR cells n (stepR cells h)) = _
    rw [ih _ (by omega) (goodZ_stepR cells hd lo h hlo hg), q_stepR hd lo h hlo hg]
    omega

theorem q_iterL {cells : List Iv} (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) (hi : ℤ)
    (n : ℕ) : ∀ l, l ≤ hi → GoodZ cells l hi →
      qcountZ cells (iterL cells n l) hi = qcountZ cells l hi + n := by
  induction n with
  | zero => intro l _ _; simp [iterL]
  | succ n ih =>
    intro l hl hg
    have h1 := stepL_lt cells l
    show qcountZ cells (iterL cells n (stepL cells l)) hi = _
    rw [ih _ (by omega) (goodZ_stepL cells hd l hi hl hg), q_stepL hd l hi hl hg]
    omega

end A0

/-- `qcountZ` counts the cells of the partition that meet `[lo, hi]` (disjoint stored cells). -/
theorem qcountZ_eq_card (cells : List Iv) (hd : cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (lo hi : ℤ) : qcountZ cells lo hi = ((Finset.Icc lo hi).image (cellIdx cells)).card :=
  A0.qcountZ_card hd lo hi

/-- `preimage` adds exactly `2d` cells to the cells of `I` (the volume is all of `ℤ`).
(That `snap`/`preimage` are unions of cells containing `I` is proved in `PPLemmas.lean`.) -/
theorem qcount_preimage (cells : List Iv) (hd : cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (I : Iv) (d : ℕ) : qcount cells (preimage cells I d) = qcount cells I + 2 * d := by
  obtain ⟨hs, _⟩ := unionOfCells_snap cells hd I
  have hS := (snap cells I).le
  have hg : GoodZ cells (snap cells I).lo (snap cells I).hi := hs
  have hR := goodZ_iterR cells hd (snap cells I).lo d (snap cells I).hi hS hg
  have hle : (snap cells I).lo ≤ iterR cells d (snap cells I).hi :=
    hS.trans (le_iterR cells d _)
  unfold qcount preimage
  show qcountZ cells (iterL cells d (snap cells I).lo) (iterR cells d (snap cells I).hi) = _
  rw [A0.q_iterL hd _ d _ hle hR, A0.q_iterR hd _ d _ hS hg, A0.q_snap hd I]
  omega

/-- `gap`: the number of sites strictly between; `0` if the intervals meet. -/
theorem gap_spec (I J : Iv) :
    (I.Meets J → I.gap J = 0) ∧ (I.hi < J.lo → (I.gap J : ℤ) = J.lo - I.hi - 1) ∧
      (J.hi < I.lo → (I.gap J : ℤ) = I.lo - J.hi - 1) ∧ I.gap J = J.gap I := by
  have := I.le
  have := J.le
  unfold Iv.gap Iv.Meets
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
  · omega
  · omega
  · omega
  · rw [max_comm I.lo J.lo, min_comm I.hi J.hi]

/-- `sortIvs` sorts in endpoint order and is a permutation. -/
theorem sortIvs_spec (l : List Iv) :
    (sortIvs l).Perm l ∧ (sortIvs l).Pairwise (fun x y => x.lexLE y = true) := by
  have hins : ∀ (x : Iv) (l : List Iv), insertIv x l =
      l.orderedInsert (fun a b : Iv => a.lexLE b = true) x := by
    intro x l
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp only [insertIv, List.orderedInsert]
      rw [ih]
  have hsort : sortIvs l = l.insertionSort (fun a b : Iv => a.lexLE b = true) := by
    have hfun : insertIv = List.orderedInsert (fun a b : Iv => a.lexLE b = true) :=
      funext fun x => funext fun l => hins x l
    unfold sortIvs
    rw [hfun]
    rfl
  have : Std.Total (fun a b : Iv => a.lexLE b = true) := ⟨by
    intro a b
    simp only [Iv.lexLE, decide_eq_true_eq]
    omega⟩
  have : IsTrans Iv (fun a b : Iv => a.lexLE b = true) := ⟨by
    intro a b c
    simp only [Iv.lexLE, decide_eq_true_eq]
    omega⟩
  rw [hsort]
  exact ⟨List.perm_insertionSort _ l, List.pairwise_insertionSort _ l⟩

end PP
