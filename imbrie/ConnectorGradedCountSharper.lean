import imbrie.ConnectorGradedCountSharp

/-! # Live labels of the connector-graded run: a count with a smaller base

`ConnectorGradedCountSharp.lean` proves at most `exp 62 ^ d` live labels of
degree `d` per anchor. Its constant is dominated by rotations `0` and `1`,
where the step `live_step` pays the placement polynomial `polyK k` of shells
with connectors. At rotations `0` and `1` there are no atoms at all
(`atoms_isEmpty`), so every live shell index of a principal is the base shell
(`liveIdx_base`) and the factor is `1`, not `polyK k` (`live_step_low`). With
weights `3`, `2` at `k = 0, 1` and `18·(2/3)^k` from `k = 2` the exponent is

  `sharperBase = exp 33`,   `Real.log sharperBase = 33`  (`log_sharperBase`).

The statements are those of `ConnectorGradedCountSharp.lean`, for the same
predicates and the same counted sets, with `sharperBase` for `sharpBase`.
-/

noncomputable section
open MBL Finset BoundedMBL.Interaction
namespace ImbrieModel.GraphRotation.ConnectorGraded.CountSharper
open ImbrieModel.GraphMultisetCount ImbrieModel.GraphRotation.ConnectorGraded.Count
open ImbrieModel.GraphPhysicalClasses
attribute [local instance] Classical.propDecidable

variable {L N : ℕ}

/-! ## No connectors at rotations 0 and 1 -/

/-- At rotations `0` and `1` there are no atoms at all. -/
theorem atoms_isEmpty (L N : ℕ) {k : ℕ} (hk : k ≤ 1) :
    IsEmpty (cfamily L N k).atoms.Label := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · exact ⟨fun Y => Empty.elim (Y : Empty)⟩
  · refine ⟨fun Y => ?_⟩
    rcases Y with Y | i
    · exact Empty.elim (Y : Empty)
    · have h : (cfamily L N 0).flip i.val = 0 := i.property.2
      have h' : (Pi.single (i.val : Fin L) 1 : Config L) = 0 := h
      have := congrFun h' (i.val : Fin L)
      have h2 : (Pi.single (i.val : Fin L) 1 : Config L) (i.val : Fin L) = 1 :=
        Pi.single_eq_same _ _
      exact one_ne_zero ((h2.symm.trans this).trans rfl)

/-- No atom is live at rotations `0` and `1`. -/
theorem not_liveAtom (L N : ℕ) {k : ℕ} (hk : k ≤ 1) (Y : (cfamily L N k).atoms.Label) :
    ¬ LiveAtom L N k Y :=
  fun _ => (atoms_isEmpty L N hk).false Y

/-- At rotations `0` and `1` a live shell index of any principal is the base
shell. -/
theorem liveIdx_base {k : ℕ} (hk : k ≤ 1) {l r m n : ℕ}
    (σ : ShellIdx (Con (cfamily L N k)) m n)
    (h : LiveIdx (cfamily L N k) (LiveAtom L N k) l r σ) : σ = Sum.inl () := by
  have sp : ∀ {x y : ℕ} {Y : Con (cfamily L N k)},
      Sp (cfamily L N k) (LiveAtom L N k) x y Y → False := by
    rintro x y (_ | A) h
    · exact h
    · exact not_liveAtom L N hk A h.1
  rcases σ with u | ⟨x, Y⟩ | ⟨κ, Y⟩ | ⟨x, κ, Y⟩ | ⟨x, κ, Y, Y'⟩ | ⟨x, κ, Y, Y'⟩
  · rfl
  · exact (sp h).elim
  · exact (sp h).elim
  · exact (sp h).elim
  · exact (sp h.1).elim
  · exact (sp h.1).elim

/-- The live shell indices of any label at rotation `0` or `1`: only the base
shell, of connector degree `0`. -/
theorem liveShellIdx_card_le_one (L N : ℕ) {k : ℕ} (hk : k ≤ 1) (i : (cfamily L N k).Label)
    (m : ℕ) : (liveShellIdx L N k i m).card ≤ if m = 0 then 1 else 0 := by
  have sub : liveShellIdx L N k i m ⊆ if m = 0 then {Sum.inl ()} else ∅ := by
    intro σ hσ
    obtain ⟨li, deg⟩ := (mem_filter.mp hσ).2
    have e := liveIdx_base hk σ li
    subst e
    have hm : m = 0 := deg.symm
    simp [hm]
  refine (card_le_card sub).trans ?_
  split_ifs
  · exact card_singleton _ |>.le
  · simp

/-! ## The shells near an anchor, restated -/

private abbrev ShS (L N k : ℕ) := shells (cfamily L N k) (cut (k+1))
private abbrev BirthS (L N k : ℕ) (j : Fin N) :=
  (layer (ShS L N k) (cfamily L N k).toFamily (j.val+1)).Label

private def nearShellsS (L N k n : ℕ) (z : Fin L) : Finset (ShS L N k).Label :=
  univ.filter fun q => LiveShell (cfamily L N k) (cut (k+1)) (Live L N k) (LiveAtom L N k) q ∧
    Count.anchor L N k q.1.val ∈ nearSites L z.val (3*n)

private theorem near_countS {ι : Type*} [DecidableEq ι] (y r : ℕ) (S : Fin L → Finset ι) {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ z, ((S z).card : ℝ) ≤ b) :
    ((((nearSites L y r).biUnion S).card : ℕ) : ℝ) ≤ (2*r+1)*b := by
  calc
    _ ≤ ∑ z ∈ nearSites L y r, ((S z).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := nearSites L y r) (t := S))
    _ ≤ ∑ _z ∈ nearSites L y r, b := sum_le_sum fun z _ => h z
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast nearSites_card (L := L) y r) hb

/-- At rotation `0` or `1` there are at most `7n·a^g` live shells of degree `g`
near an anchor: one per principal (`types_count` has the factor `polyK k`). -/
private theorem types_low {k n : ℕ} (hk : k ≤ 1) (hn : 1 ≤ n) (z : Fin L) {a : ℝ} (a1 : 1 ≤ a)
    (old : ∀ m z, ((liveRooted L N k m z).card : ℝ) ≤ a^m) (g : ℕ) :
    ((univ.filter (fun t : ↥(nearShellsS L N k n z) => (ShS L N k).degree t.val = g)).card : ℝ)
      ≤ (7*n*1)*a^g := by
  have a0 : 0 ≤ a := by linarith
  have inj := card_le_card_of_injOn (s := univ.filter
      (fun t : ↥(nearShellsS L N k n z) => (ShS L N k).degree t.val = g))
    (t := (nearSites L z.val (3*n)).biUnion (liveRooted L N k g))
    (fun t => t.val.1.val)
    (fun t ht => by
      obtain ⟨⟨lv, li⟩, near⟩ := (mem_filter.mp t.property).2
      have deg : (cfamily L N k).degree t.val.1.val +
          t.val.2.conDeg (conDeg (cfamily L N k)) = g := (mem_filter.mp ht).2
      have e := liveIdx_base hk _ li
      have c0 : t.val.2.conDeg (conDeg (cfamily L N k)) = 0 := by rw [e]; rfl
      have dg : (cfamily L N k).degree t.val.1.val = g := by omega
      exact mem_biUnion.mpr ⟨_, near, mem_liveRooted.mpr ⟨dg, rfl, lv⟩⟩)
    (fun t _ t' _ eq => by
      obtain ⟨⟨p, σ⟩, ht⟩ := t
      obtain ⟨⟨p', σ'⟩, ht'⟩ := t'
      have e : p = p' := Subtype.ext eq
      subst e
      have s1 := liveIdx_base hk σ ((mem_filter.mp ht).2.1).2
      have s2 := liveIdx_base hk σ' ((mem_filter.mp ht').2.1).2
      have e2 : σ = σ' := s1.trans s2.symm
      subst e2
      rfl)
  have h := ((Nat.cast_le (α := ℝ)).mpr inj).trans
    (near_countS z.val (3*n) _ (pow_nonneg a0 _) (old g))
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg a0 _))
  have : (1:ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  linarith

private theorem unpack_lengthS {ι κ : Type} (p : ℕ) (w : Word ι κ p) :
    (unpack p w).2.length = p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    obtain ⟨_,w⟩ := w
    exact congrArg Nat.succ (ih w)

private theorem arityS {k : ℕ} (j : Fin N) (c : BirthS L N k j) : c.val.2.card = j.val+1 := by
  obtain ⟨w,_,hw⟩ := mem_image.mp c.property
  rw [← hw]
  change (unpack (j.val+1) w).2.length = j.val+1
  exact unpack_lengthS _ w

private theorem birth_memS {k n : ℕ} {z : Fin L} {j : Fin N} {c : BirthS L N k j}
    (h : (Sum.inr ⟨j,c⟩ : (cfamily L N (k+1)).Label) ∈ liveRooted L N (k+1) n z) :
    c.val.1 ∈ liveRooted L N k ((cfamily L N k).degree c.val.1) z ∧
    (∀ q ∈ c.val.2, q ∈ nearShellsS L N k n z) ∧
    (cfamily L N k).degree c.val.1 + (c.val.2.map (ShS L N k).degree).sum = n ∧
    (cfamily L N k).degree c.val.1 < n ∧ 2*cut k ≤ n := by
  obtain ⟨deg, anchorEq, seedLive, shellsLive, span⟩ := mem_liveRooted.mp h
  have layerEq : (cfamily L N k).degree c.val.1 + (c.val.2.map (ShS L N k).degree).sum = n :=
    deg
  change Count.anchor L N k c.val.1 = z at anchorEq
  have span' : keyRight (cfamily L N k) (ShS L N k) (shellRight (cfamily L N k) (cut (k+1)))
      (j.val+1) c + 1 ≤ keyLeft (cfamily L N k) (ShS L N k)
        (shellLeft (cfamily L N k) (cut (k+1))) (j.val+1) c +
      3 * ((cfamily L N k).degree c.val.1 + (c.val.2.map (ShS L N k).degree).sum) := span
  have size := layer_lower (ShS L N k) (cfamily L N k).toFamily
    (shells_lower (cfamily L N k) (cut k) (cut (k+1)) (clower L N k)) (clower L N k) (j.val+1) c
  have size' : (j.val+1+1)*cut k ≤
      (cfamily L N k).degree c.val.1 + (c.val.2.map (ShS L N k).degree).sum := size
  refine ⟨mem_liveRooted.mpr ⟨rfl, anchorEq, seedLive⟩, ?_, layerEq, ?_, ?_⟩
  · intro q hq
    have lo : keyLeft (cfamily L N k) (ShS L N k) (shellLeft (cfamily L N k) (cut (k+1)))
        (j.val+1) c ≤ shellLeft (cfamily L N k) (cut (k+1)) q :=
      min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (Multiset.mem_toFinset.mpr hq)))
    have hi : shellRight (cfamily L N k) (cut (k+1)) q ≤ keyRight (cfamily L N k) (ShS L N k)
        (shellRight (cfamily L N k) (cut (k+1))) (j.val+1) c :=
      le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ (Multiset.mem_toFinset.mpr hq)))
    have slo : keyLeft (cfamily L N k) (ShS L N k) (shellLeft (cfamily L N k) (cut (k+1)))
        (j.val+1) c ≤ (cfamily L N k).left c.val.1 := min'_le _ _ (mem_insert_self _ _)
    have shi : (cfamily L N k).right c.val.1 ≤ keyRight (cfamily L N k) (ShS L N k)
        (shellRight (cfamily L N k) (cut (k+1))) (j.val+1) c := le_max' _ _ (mem_insert_self _ _)
    have w := window_in (r₀ := (cfamily L N k).right q.1.val) q.2 le_rfl
    have w1 : shellLeft (cfamily L N k) (cut (k+1)) q ≤ (cfamily L N k).left q.1.val := w.1
    have w2 : (cfamily L N k).right q.1.val ≤ shellRight (cfamily L N k) (cut (k+1)) q := w.2
    have aq := Count.anchor_mem k q.1.val
    have as := Count.anchor_mem k c.val.1
    rw [anchorEq] at as
    exact mem_filter.mpr ⟨mem_univ _, shellsLive q hq, mem_nearSites.mpr (by omega)⟩
  · have card := arityS j c
    obtain ⟨q, hq⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < c.val.2.card)
    have pos : 1 ≤ (ShS L N k).degree q :=
      (cut_pos k).trans (shells_lower (cfamily L N k) (cut k) (cut (k+1)) (clower L N k) q)
    have le := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (ShS L N k).degree hq)
    omega
  · have : 2*cut k ≤ (j.val+1+1)*cut k := Nat.mul_le_mul_right _ (by omega)
    omega

private theorem multiplicitiesS {ι : Type*} [DecidableEq ι] (T : Finset ι) (d : ι → ℕ)
    (m : Multiset ι) (near : ∀ a ∈ m, a ∈ T) (pos : ∀ i ∈ T, 1 ≤ d i) :
    (fun i : ↥T => m.count i.val) ∈ multisets (fun i : ↥T => d i.val) (m.map d).sum := by
  have eq : ∑ i : ↥T, m.count i.val * d i.val = (m.map d).sum := by
    calc
      _ = ∑ i ∈ T, m.count i * d i := Finset.sum_attach T _
      _ = ∑ i ∈ m.toFinset, m.count i * d i := (sum_subset
        (fun i hi => near i (Multiset.mem_toFinset.mp hi))
        (fun i _ miss => by
          simp [Multiset.count_eq_zero.mpr (fun h => miss (Multiset.mem_toFinset.mpr h))])).symm
      _ = _ := by simpa using (Finset.sum_multiset_map_count m d).symm
  apply mem_filter.mpr
  refine ⟨Fintype.mem_piFinset.mpr (fun i => mem_range.mpr ?_),eq⟩
  have single := single_le_sum (s := (univ : Finset T)) (f := fun j => m.count j.val * d j.val)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [eq] at single
  exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right _ (pos _ i.property)).trans single)

/-! ## One rotation at rotations 0 and 1 -/

/-- **One rotation without connectors.** The statement of `Count.live_step`
at `k ≤ 1`, with `polyK k` replaced by `1`, and no hypothesis on atoms. -/
theorem live_step_low (L N k : ℕ) (hk : k ≤ 1) {a s : ℝ} (a2 : 2 ≤ a) (s0 : 0 < s)
    (old : ∀ m z, ((liveRooted L N k m z).card : ℝ) ≤ a^m) (z : Fin L) (n : ℕ) :
    ((liveRooted L N (k+1) n z).card : ℝ) ≤ (liveRooted L N k n z).card +
      if 2*cut k ≤ n then ∑ b ∈ range n, ((liveRooted L N k b z).card : ℝ) *
        (a^(n-b)*Real.exp (s*((n-b : ℕ) : ℝ)) *
          Real.exp ((2*7*1*(Real.exp (-s*cut k)/(1-Real.exp (-s))))*n))
        else 0 := by
  classical
  let T := nearShellsS L N k n z
  let G := ShS L N k
  let F := (cfamily L N k).toFamily
  let d (i : ↥T) := G.degree i.val
  let encode : (cfamily L N (k+1)).Label → F.Label ⊕ (F.Label × (↥T → ℕ))
    | .inl i => .inl i.val
    | .inr ⟨_,c⟩ => .inr (c.val.1,fun t => c.val.2.count t.val)
  let S := liveRooted L N (k+1) n z
  let target := (liveRooted L N k n z).disjSum (if 2*cut k ≤ n then
    (range n).biUnion (fun b => (liveRooted L N k b z) ×ˢ multisets d (n-b)) else ∅)
  have maps : ∀ i ∈ S, encode i ∈ target := by
    rintro (i|⟨j,c⟩) hi
    · exact inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)
    · obtain ⟨seed,near,total,lt,large⟩ := birth_memS hi
      apply inr_mem_disjSum.mpr
      simp only [large,↓reduceIte]
      apply mem_biUnion.mpr
      refine ⟨(cfamily L N k).degree c.val.1,mem_range.mpr lt,mem_product.mpr ⟨seed,?_⟩⟩
      have e : n - (cfamily L N k).degree c.val.1 =
          (c.val.2.map (ShS L N k).degree).sum := by omega
      change (fun t : ↥T => c.val.2.count t.val) ∈ multisets d _
      rw [e]
      exact multiplicitiesS T G.degree _ near (fun t _ => (cut_pos k).trans
        (shells_lower (cfamily L N k) (cut k) (cut (k+1)) (clower L N k) t))
  have inject : Set.InjOn encode S := by
    rintro (i|⟨j,c⟩) hi (i'|⟨j',c'⟩) hi' eq
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj eq))
    · contradiction
    · contradiction
    · have pair := Sum.inr.inj eq
      have equal : c.val.2 = c'.val.2 := by
        apply Multiset.ext.mpr
        intro t
        by_cases ht : t ∈ T
        · exact congrFun (congrArg Prod.snd pair) ⟨t,ht⟩
        · have absent := fun (h : t ∈ c.val.2) => ht ((birth_memS hi).2.1 t h)
          have absent' := fun (h : t ∈ c'.val.2) => ht ((birth_memS hi').2.1 t h)
          simp [Multiset.count_eq_zero.mpr absent,Multiset.count_eq_zero.mpr absent']
      have sizes := congrArg Multiset.card equal
      rw [arityS j c,arityS j' c'] at sizes
      obtain rfl : j = j' := Fin.ext (by omega)
      have seedEq : c.val.1 = c'.val.1 := congrArg (Prod.fst : F.Label × (↥T → ℕ) → F.Label) pair
      have keyEq : c = c' := Subtype.ext (Prod.ext seedEq equal)
      cases keyEq
      rfl
  have bound := (Nat.cast_le (α := ℝ)).mpr (card_le_card_of_injOn encode maps inject)
  dsimp only [target] at bound
  rw [card_disjSum,Nat.cast_add] at bound
  apply bound.trans (add_le_add_right _ _)
  split_ifs with large
  · have hn := (cut_pos k).trans (by omega : cut k ≤ n)
    have sized (m : ℕ) := multiset_count_vertex d m (cut k) n a2 s0
      (c := 7) (by norm_num) (K := 1) zero_le_one (cut_pos k)
      (fun t => shells_lower (cfamily L N k) (cut k) (cut (k+1)) (clower L N k) t.val)
      (types_low hk hn z (by linarith : 1 ≤ a) old)
    calc
      _ ≤ ∑ b ∈ range n, (((liveRooted L N k b z) ×ˢ multisets d (n-b)).card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := range n) (t := fun b =>
          (liveRooted L N k b z) ×ˢ multisets d (n-b)))
      _ ≤ _ := sum_le_sum fun b _ => by
        rw [card_product,Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (sized (n-b)) (Nat.cast_nonneg _)
  · simp

/-! ## The weights

`pk k` is the placement factor of the step: `1` at `k = 0, 1`, `polyK k` from
`k = 2`. The weights are `3`, `2` at `k = 0, 1` and `18·(2/3)^k` from `k = 2`. -/

/-- The placement factor of rotation `k`. -/
def pk : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k+2 => polyK (k+2)

theorem pk_nonneg (k : ℕ) : 0 ≤ pk k := by
  rcases k with _ | _ | k
  · exact zero_le_one
  · exact zero_le_one
  · exact polyK_nonneg _

/-- **One rotation, all rotations.** `Count.live_step` with `polyK k` replaced by
`pk k`: the factor is `1` at `k = 0, 1`. -/
theorem live_step_sharper (L N k : ℕ) {a s : ℝ} (a2 : 2 ≤ a) (s0 : 0 < s)
    (old : ∀ m z, ((liveRooted L N k m z).card : ℝ) ≤ a^m)
    (oldA : ∀ m z, ((liveAtoms L N k m z).card : ℝ) ≤ a^m) (z : Fin L) (n : ℕ) :
    ((liveRooted L N (k+1) n z).card : ℝ) ≤ (liveRooted L N k n z).card +
      if 2*cut k ≤ n then ∑ b ∈ range n, ((liveRooted L N k b z).card : ℝ) *
        (a^(n-b)*Real.exp (s*((n-b : ℕ) : ℝ)) *
          Real.exp ((2*7*pk k*(Real.exp (-s*cut k)/(1-Real.exp (-s))))*n))
        else 0 := by
  rcases k with _ | _ | k
  · exact live_step_low L N 0 (by norm_num) a2 s0 old z n
  · exact live_step_low L N 1 (by norm_num) a2 s0 old z n
  · exact Count.live_step L N (k+2) a2 s0 old oldA z n

/-- The exponential weight of rotation `k`. -/
def sl : ℕ → ℝ
  | 0 => 3
  | 1 => 2
  | k+2 => 18*(2/3:ℝ)^(k+2)

/-- The fee of `live_step_sharper` at `s = sl k`. -/
def fee (k : ℕ) : ℝ := 2*7*pk k*(Real.exp (-sl k*cut k)/(1-Real.exp (-sl k)))

/-- The exponent lost at rotation `k`. -/
def loss (k : ℕ) : ℝ := sl k + fee k + (1+1/sl k)/(2*(cut k : ℝ))

/-- The base after `k` rotations. -/
def base (k : ℕ) : ℝ := 2 * Real.exp (∑ j ∈ range k, loss j)

theorem sl_pos (k : ℕ) : 0 < sl k := by
  rcases k with _ | _ | k
  · exact (by norm_num : (0:ℝ) < 3)
  · exact (by norm_num : (0:ℝ) < 2)
  · change 0 < 18*(2/3:ℝ)^(k+2)
    positivity

theorem fee_nonneg (k : ℕ) : 0 ≤ fee k := by
  have := (CountSharp.inv_one_sub_exp_neg_le (sl_pos k)).1
  have := pk_nonneg k
  unfold fee
  positivity

theorem loss_nonneg (k : ℕ) : 0 ≤ loss k := by
  have := sl_pos k
  have := fee_nonneg k
  have : (0:ℝ) < cut k := by exact_mod_cast cut_pos k
  unfold loss
  positivity

private theorem cut_real (k : ℕ) : (15/8:ℝ)^k ≤ cut k := by
  have h := Nat.le_ceil ((15/8:ℚ)^k)
  have cast := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at cast
  exact cast

private theorem inv_cut (k : ℕ) : 1/(cut k : ℝ) ≤ (8/15:ℝ)^k := by
  rw [one_div, show (8/15:ℝ)^k = ((15/8:ℝ)^k)⁻¹ by rw [← inv_pow]; norm_num]
  exact inv_anti₀ (by positivity) (cut_real k)

private theorem inv_sl (k : ℕ) : 1/sl (k+2) = (1/18)*(3/2:ℝ)^(k+2) := by
  change 1/(18*(2/3:ℝ)^(k+2)) = _
  rw [one_div, mul_inv, ← inv_pow]
  norm_num

private theorem exp_neg_le (x : ℝ) (n : ℕ) (hx : x = n) {c : ℝ} (hc : 0 < c)
    (h : c ≤ (2.718:ℝ)^n) : Real.exp (-x) ≤ c⁻¹ := by
  subst hx
  have h1 : (2.718:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have e : Real.exp (n:ℝ) = Real.exp 1 ^ n := by
    rw [← Real.exp_nat_mul]
    simp
  rw [Real.exp_neg, e]
  exact inv_anti₀ hc (h.trans (pow_le_pow_left₀ (by norm_num) h1 n))

private theorem exp_neg_three : Real.exp (-3) ≤ 1/20 := by
  have := exp_neg_le 3 3 (by norm_num) (c := 20) (by norm_num) (by norm_num)
  simpa using this

/-- The first rotation: weight `3`, no connectors, `loss 0 ≤ 4.41`. -/
theorem loss_zero : loss 0 ≤ 441/100 := by
  have x0 := Real.exp_pos (-3)
  have hx := exp_neg_three
  have c0 : ((cut 0 : ℕ) : ℝ) = 1 := by
    rw [first_cuts.1]
    norm_num
  have e : loss 0 = 3 + 2*7*1*(Real.exp (-3*((cut 0:ℕ):ℝ))/(1-Real.exp (-3))) +
      (1+1/3)/(2*((cut 0:ℕ):ℝ)) := rfl
  rw [e, c0, mul_one]
  have f : Real.exp (-3)/(1-Real.exp (-3)) ≤ 1/19 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

/-- The second rotation: weight `2`, no connectors, `loss 1 ≤ 2.68`. -/
theorem loss_one : loss 1 ≤ 268/100 := by
  have h2 := exp_neg_le 2 2 (by norm_num) (c := 7) (by norm_num) (by norm_num)
  have h4 := exp_neg_le 4 4 (by norm_num) (c := 54) (by norm_num) (by norm_num)
  have x2 : Real.exp (-2) ≤ 1/7 := by simpa using h2
  have x4 : Real.exp (-4) ≤ 1/54 := by simpa using h4
  have x0 := Real.exp_pos (-2)
  have c1 : ((cut 1 : ℕ) : ℝ) = 2 := by
    rw [first_cuts.2.1]
    norm_num
  have e : loss 1 = 2 + 2*7*1*(Real.exp (-2*((cut 1:ℕ):ℝ))/(1-Real.exp (-2))) +
      (1+1/2)/(2*((cut 1:ℕ):ℝ)) := rfl
  rw [e, c1, show (-2*2 : ℝ) = -4 by norm_num]
  have f : Real.exp (-4)/(1-Real.exp (-2)) ≤ 7/324 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

/-! ## From rotation two on -/

/-- The numeral in front of the geometric majorant of `fee (k+2)`. -/
def feeC : ℝ := 2*7*230496*(1/20)*(1/2)*(64^2*(1/128)^5*(3/2)^2)

/-- The fees from rotation two on are geometrically small:
`fee (k+2) ≤ 0.0217·(3/4)^k`. -/
theorem fee_majorant (k : ℕ) : fee (k+2) ≤ feeC*(3/4:ℝ)^k := by
  have hs : 0 < sl (k+2) := sl_pos _
  obtain ⟨den0, den⟩ := CountSharp.inv_one_sub_exp_neg_le hs
  have one : (1:ℝ) ≤ (3/2:ℝ)^k := one_le_pow₀ (by norm_num)
  have den' : (1-Real.exp (-sl (k+2)))⁻¹ ≤ (1/2)*(3/2:ℝ)^(k+2) := by
    rw [inv_sl] at den
    have : (3/2:ℝ)^(k+2) = (3/2)^k*(9/4) := by
      rw [pow_add]
      norm_num
    rw [this] at den ⊢
    linarith
  have arg : 5*((k:ℝ)+5)+3 ≤ sl (k+2)*cut (k+2) := by
    have bern := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/4) k
    have e : (2/3:ℝ)^(k+2)*(15/8:ℝ)^(k+2) = (25/16)*(1+1/4:ℝ)^k := by
      rw [← mul_pow, show (2/3:ℝ)*(15/8) = 1+1/4 by norm_num, pow_add]
      ring
    have c := mul_le_mul_of_nonneg_left (cut_real (k+2)) (by positivity : (0:ℝ) ≤ (2/3:ℝ)^(k+2))
    change 5*((k:ℝ)+5)+3 ≤ 18*(2/3:ℝ)^(k+2)*cut (k+2)
    nlinarith
  have expBound : Real.exp (-(sl (k+2)*cut (k+2))) ≤ (1/128:ℝ)^(k+5)*(1/20) := by
    have mono : Real.exp (-(sl (k+2)*cut (k+2))) ≤
        Real.exp (((k+5 : ℕ) : ℝ) * (-5) + (-3)) :=
      Real.exp_le_exp.mpr (by push_cast; linarith)
    refine mono.trans ?_
    rw [Real.exp_add, Real.exp_nat_mul]
    refine mul_le_mul ?_ exp_neg_three (Real.exp_pos _).le (by positivity)
    refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ _
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) CountSharp.exp_five
  have poly := polyK_le (k+2)
  have p0 := polyK_nonneg (k+2)
  have e0 : 0 ≤ Real.exp (-(sl (k+2)*cut (k+2))) := (Real.exp_pos _).le
  have d0 : 0 ≤ (1-Real.exp (-sl (k+2)))⁻¹ := inv_nonneg.mpr den0.le
  have pk2 : pk (k+2) = polyK (k+2) := rfl
  calc
    fee (k+2) = 2*7*(polyK (k+2)*(Real.exp (-(sl (k+2)*cut (k+2)))*
        (1-Real.exp (-sl (k+2)))⁻¹)) := by
      unfold fee
      rw [pk2, neg_mul, div_eq_mul_inv]
      ring
    _ ≤ 2*7*((230496*(64:ℝ)^(k+2))*(((1/128:ℝ)^(k+5)*(1/20))*
        ((1/2)*(3/2:ℝ)^(k+2)))) := by
      gcongr
    _ = feeC*((64:ℝ)^k*(1/128:ℝ)^k*(3/2:ℝ)^k) := by
      unfold feeC
      rw [pow_add, pow_add, pow_add]
      ring
    _ = _ := by
      rw [← mul_pow, ← mul_pow]
      norm_num

private theorem geom_leS {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (n : ℕ) :
    ∑ j ∈ range n, r^j ≤ (1-r)⁻¹ :=
  ((summable_geometric_of_lt_one r0 r1).sum_le_tsum _ fun _ _ => by positivity).trans_eq
    (tsum_geometric_of_lt_one r0 r1)

private theorem geom_partial {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (k : ℕ) :
    ∑ j ∈ range k, r^j ≤ 1/(1-r) := by
  rw [one_div]
  exact geom_leS r0 r1 k

/-- The loss at rotation `j+2` has a geometric majorant. -/
theorem loss_majorant (j : ℕ) : loss (j+2) ≤
    8*(2/3:ℝ)^j + feeC*(3/4:ℝ)^j + ((32/225)*(8/15:ℝ)^j + (4/225)*(4/5:ℝ)^j) := by
  have f := fee_majorant j
  have c0 : (0:ℝ) < cut (j+2) := by exact_mod_cast cut_pos (j+2)
  have ic := inv_cut (j+2)
  have e : (3/2:ℝ)^(j+2)*(8/15:ℝ)^(j+2) = (4/5:ℝ)^(j+2) := by
    rw [← mul_pow]
    norm_num
  have d : (1+1/sl (j+2))/(2*(cut (j+2) : ℝ)) ≤
      (1/2)*(8/15:ℝ)^(j+2) + (1/36)*(4/5:ℝ)^(j+2) := by
    rw [inv_sl, ← e]
    calc
      (1 + 1/18*(3/2:ℝ)^(j+2))/(2*(cut (j+2) : ℝ)) =
          (1 + 1/18*(3/2:ℝ)^(j+2))/2*(1/(cut (j+2) : ℝ)) := by
        field_simp
      _ ≤ (1 + 1/18*(3/2:ℝ)^(j+2))/2*(8/15:ℝ)^(j+2) :=
        mul_le_mul_of_nonneg_left ic (by positivity)
      _ = _ := by ring
  have l : loss (j+2) = sl (j+2) + fee (j+2) + (1+1/sl (j+2))/(2*(cut (j+2) : ℝ)) := rfl
  have s : sl (j+2) = 18*(2/3:ℝ)^(j+2) := rfl
  have p1 : (2/3:ℝ)^(j+2) = (4/9)*(2/3:ℝ)^j := by
    rw [pow_add]
    ring
  have p2 : (8/15:ℝ)^(j+2) = (64/225)*(8/15:ℝ)^j := by
    rw [pow_add]
    ring
  have p3 : (4/5:ℝ)^(j+2) = (16/25)*(4/5:ℝ)^j := by
    rw [pow_add]
    ring
  rw [p2, p3] at d
  rw [p1] at s
  linarith

/-- The partial sums of the per-rotation exponent stay below `32`. -/
theorem loss_total (k : ℕ) : ∑ j ∈ range k, loss j ≤ 32 := by
  have mono : ∑ j ∈ range k, loss j ≤ ∑ j ∈ range (2+k), loss j :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
      (fun j _ _ => loss_nonneg j)
  rw [sum_range_add] at mono
  have first : ∑ j ∈ range 2, loss j ≤ 709/100 := by
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    linarith [loss_zero, loss_one]
  have g₁ := geom_partial (r := 2/3) (by norm_num) (by norm_num) k
  have g₂ := geom_partial (r := 3/4) (by norm_num) (by norm_num) k
  have g₃ := geom_partial (r := 8/15) (by norm_num) (by norm_num) k
  have g₄ := geom_partial (r := 4/5) (by norm_num) (by norm_num) k
  have fC : (0:ℝ) ≤ feeC := by
    unfold feeC
    norm_num
  have tail : ∑ j ∈ range k, loss (2+j) ≤
      8*(1/(1-2/3)) + feeC*(1/(1-3/4)) + ((32/225)*(1/(1-8/15)) + (4/225)*(1/(1-4/5))) := by
    calc
      _ ≤ ∑ j ∈ range k, (8*(2/3:ℝ)^j + feeC*(3/4:ℝ)^j +
          ((32/225)*(8/15:ℝ)^j + (4/225)*(4/5:ℝ)^j)) :=
        sum_le_sum fun j _ => by
          rw [Nat.add_comm 2 j]
          exact loss_majorant j
      _ = 8*∑ j ∈ range k, (2/3:ℝ)^j + feeC*∑ j ∈ range k, (3/4:ℝ)^j +
          ((32/225)*∑ j ∈ range k, (8/15:ℝ)^j + (4/225)*∑ j ∈ range k, (4/5:ℝ)^j) := by
        simp only [sum_add_distrib, mul_sum]
      _ ≤ _ := by gcongr
  have num : (8*(1/(1-2/3:ℝ)) + feeC*(1/(1-3/4)) +
      ((32/225)*(1/(1-8/15)) + (4/225)*(1/(1-4/5)))) ≤ 2491/100 := by
    unfold feeC
    norm_num
  linarith

theorem base_succ (k : ℕ) : base (k+1) = base k * Real.exp (loss k) := by
  unfold base
  rw [sum_range_succ, Real.exp_add]
  ring

theorem two_le_base (k : ℕ) : 2 ≤ base k := by
  have := Real.one_le_exp (sum_nonneg (fun j (_ : j ∈ range k) => loss_nonneg j))
  unfold base
  linarith

theorem base_mono (k : ℕ) : base k ≤ base (k+1) := by
  rw [base_succ]
  have := Real.one_le_exp (loss_nonneg k)
  nlinarith [two_le_base k]

/-- The count with the rotation-dependent base. -/
theorem live_rate (L N k : ℕ) :
    (∀ m z, ((liveRooted L N k m z).card : ℝ) ≤ (base k)^m) ∧
    (∀ m z, ((liveAtoms L N k m z).card : ℝ) ≤ (base k)^m) := by
  induction k with
  | zero =>
    refine ⟨fun m z => ?_, fun m z => ?_⟩
    · have sub : liveRooted L N 0 m z ⊆ {z} :=
        fun _ hi => mem_singleton.mpr (mem_liveRooted.mp hi).2.1
      have one : (liveRooted L N 0 m z).card ≤ 1 :=
        (card_le_card sub).trans_eq (card_singleton z)
      exact (Nat.cast_le_one.mpr one).trans (one_le_pow₀ (by linarith [two_le_base 0]))
    · have empty : liveAtoms L N 0 m z = ∅ :=
        eq_empty_of_forall_notMem fun Y => Empty.elim (Y : Empty)
      rw [empty, card_empty, Nat.cast_zero]
      exact pow_nonneg (by linarith [two_le_base 0]) m
  | succ k ih =>
    obtain ⟨ihL, ihA⟩ := ih
    have rate := two_le_base k
    have b0 : 0 ≤ base k := by linarith
    refine ⟨fun m z => ?_, fun m z => ?_⟩
    · have h := CountSharp.step_sharp (fun m => ((liveRooted L N k m z).card : ℝ))
        (fun m => ((liveRooted L N (k+1) m z).card : ℝ))
        (a := base k) (s := sl k) (ρ := fee k) (by linarith) (sl_pos k) (fee_nonneg k)
        (cut_pos k) (fun n => ihL n z)
        (live_step_sharper L N k rate (sl_pos k) ihL ihA z) m
      rw [base_succ]
      exact h
    · have up : (base k)^m ≤ (base (k+1))^m := pow_le_pow_left₀ b0 (base_mono k) m
      rcases atoms_step L N k m z with h | h
      · exact ((Nat.cast_le (α := ℝ)).mpr h).trans ((ihA m z).trans up)
      · exact ((Nat.cast_le (α := ℝ)).mpr h).trans ((ihL m z).trans up)

/-! ## The base -/

/-- **The count base.** -/
def sharperBase : ℝ := Real.exp 33

theorem log_sharperBase : Real.log sharperBase = 33 := Real.log_exp 33

theorem one_le_sharperBase : 1 ≤ sharperBase := Real.one_le_exp (by norm_num)

theorem base_le (k : ℕ) : base k ≤ sharperBase := by
  have two : (2:ℝ) ≤ Real.exp (7/10) := by
    have h : Real.log 2 ≤ 7/10 := by linarith [Real.log_two_lt_d9]
    calc
      (2:ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr h
  have e : Real.exp (7/10) * Real.exp 32 ≤ sharperBase := by
    unfold sharperBase
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by norm_num)
  refine le_trans ?_ e
  unfold base
  exact mul_le_mul two (Real.exp_le_exp.mpr (loss_total k)) (Real.exp_pos _).le
    (Real.exp_pos _).le

/-- **Live labels.** At every rotation `k`, in every box `L` and for every
arity cutoff `N`, at most `sharperBase^d` live labels of degree `d` have a
given anchor. -/
theorem live_card_sharper (L N k d : ℕ) (z : Fin L) :
    ((liveRooted L N k d z).card : ℝ) ≤ sharperBase^d :=
  ((live_rate L N k).1 d z).trans
    (pow_le_pow_left₀ (by linarith [two_le_base k]) (base_le k) d)

/-- **Live atoms.** At most `sharperBase^d` live atoms of degree `d` have a
given anchor. -/
theorem liveAtom_card_sharper (L N k d : ℕ) (z : Fin L) :
    ((liveAtoms L N k d z).card : ℝ) ≤ sharperBase^d :=
  ((live_rate L N k).2 d z).trans
    (pow_le_pow_left₀ (by linarith [two_le_base k]) (base_le k) d)

/-- The semantic form, for one sample: labels of degree `d` anchored at `z`
whose row is not identically zero. -/
theorem nonzero_card_sharper (γ : ℝ) (ω : Disorder) (o : ℤ) (L N k d : ℕ) (z : Fin L) :
    (((univ.filter fun i : (cfamily L N k).Label => (cfamily L N k).degree i = d ∧
      Count.anchor L N k i = z ∧ ∃ t, (csnapshot γ ω o L N k).rows i t ≠ 0).card : ℕ) : ℝ) ≤
      sharperBase^d := by
  refine le_trans ?_ (live_card_sharper L N k d z)
  exact_mod_cast card_le_card fun i hi => by
    obtain ⟨deg, an, t, ne⟩ := (mem_filter.mp hi).2
    exact mem_liveRooted.mpr ⟨deg, an, live_of_nonzero γ ω o L N k i t ne⟩

/-! ## Labels through a site -/

private theorem widthS (d : ℕ) : (6*(d:ℝ)+1) ≤ (7:ℝ)^d := by
  have := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 6) d
  norm_num at this
  linarith

private theorem reading_boundS {ι : Type*} [DecidableEq ι] (S : Finset ι) (R : Fin L → Finset ι)
    (x d : ℕ) (sub : S ⊆ (nearSites L x (3*d)).biUnion R)
    (h : ∀ z, ((R z).card : ℝ) ≤ sharperBase^d) : (S.card : ℝ) ≤ (6*d+1)*sharperBase^d := by
  have p0 : 0 ≤ sharperBase^d := pow_nonneg (zero_le_one.trans one_le_sharperBase) d
  calc
    (S.card : ℝ) ≤ (((nearSites L x (3*d)).biUnion R).card : ℕ) := by
      exact_mod_cast card_le_card sub
    _ ≤ (2*((3*d : ℕ) : ℝ)+1)*sharperBase^d := near_countS x (3*d) R p0 h
    _ = _ := by
      push_cast
      ring

private theorem poly_to_powS (c : ℝ) (d : ℕ) (h : c ≤ (6*d+1)*sharperBase^d) :
    c ≤ (7*sharperBase)^d := by
  have p0 : 0 ≤ sharperBase^d := pow_nonneg (zero_le_one.trans one_le_sharperBase) d
  rw [mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right (widthS d) p0)

/-- Live labels of degree `d` whose declared interval contains a given site:
at most `(6d+1)·sharperBase^d`. -/
theorem live_reading_card_poly (L N k d x : ℕ) :
    ((liveReading L N k d x).card : ℝ) ≤ (6*d+1)*sharperBase^d := by
  refine reading_boundS _ (liveRooted L N k d) x d (fun i hi => ?_) (live_card_sharper L N k d)
  obtain ⟨deg, lv, h1, h2⟩ := (mem_filter.mp hi).2
  have an := Count.anchor_mem k i
  have sp := live_span L N k i lv
  exact mem_biUnion.mpr ⟨Count.anchor L N k i, mem_nearSites.mpr (by omega),
    mem_liveRooted.mpr ⟨deg, rfl, lv⟩⟩

/-- Live atoms of degree `d` whose declared interval contains a given site:
at most `(6d+1)·sharperBase^d`. -/
theorem liveAtom_reading_card_poly (L N k d x : ℕ) :
    ((liveAtomReading L N k d x).card : ℝ) ≤ (6*d+1)*sharperBase^d := by
  refine reading_boundS _ (liveAtoms L N k d) x d (fun Y hY => ?_)
    (liveAtom_card_sharper L N k d)
  obtain ⟨deg, lv, h1, h2⟩ := (mem_filter.mp hY).2
  have an := atomAnchor_mem k Y
  have sp := liveAtom_span L N k Y lv
  exact mem_biUnion.mpr ⟨atomAnchor L N k Y, mem_nearSites.mpr (by omega),
    mem_liveAtoms.mpr ⟨deg, rfl, lv⟩⟩

/-- The shape of `live_reading_card_le`: at most `(7·sharperBase)^d`. -/
theorem live_reading_card_sharper (L N k d x : ℕ) :
    ((liveReading L N k d x).card : ℝ) ≤ (7*sharperBase)^d :=
  poly_to_powS _ d (live_reading_card_poly L N k d x)

/-- The shape of `liveAtom_reading_card_le`: at most `(7·sharperBase)^d`. -/
theorem liveAtom_reading_card_sharper (L N k d x : ℕ) :
    ((liveAtomReading L N k d x).card : ℝ) ≤ (7*sharperBase)^d :=
  poly_to_powS _ d (liveAtom_reading_card_poly L N k d x)

/-! ## Shells of one principal

`idx_card` and its lemmas are private in `ConnectorGradedCountSharp.lean`; they
are restated here without change. -/

private theorem mem_conSet_none (k y : ℕ) : (none : Con (cfamily L N k)) ∈ conSet L N k y 0 :=
  mem_filter.mpr ⟨mem_univ _, rfl, fun _ h => by cases h⟩

private theorem mem_conSet_some {k y : ℕ} {A : (cfamily L N k).atoms.Label}
    (lA : LiveAtom L N k A) (h1 : (cfamily L N k).atomLeft A ≤ y)
    (h2 : y ≤ (cfamily L N k).atomRight A) :
    (some A : Con (cfamily L N k)) ∈ conSet L N k y ((cfamily L N k).atoms.degree A) :=
  mem_filter.mpr ⟨mem_univ _, rfl, fun B h => by
    cases Option.some.inj h
    exact ⟨lA, h1, h2⟩⟩

private theorem conSet_card {k : ℕ} {a : ℝ} (a1 : 1 ≤ a)
    (oldA : ∀ m z, ((liveAtoms L N k m z).card : ℝ) ≤ a^m) (y m : ℕ) :
    ((conSet L N k y m).card : ℝ) ≤ (6*m+2)*a^m := by
  have sub : conSet L N k y m ⊆
      insert none (((nearSites L y (3*m)).biUnion (liveAtoms L N k m)).image some) := by
    rintro (_ | A) hc
    · exact mem_insert_self _ _
    · obtain ⟨deg, live⟩ := (mem_filter.mp hc).2
      obtain ⟨lA, h1, h2⟩ := live A rfl
      have an := atomAnchor_mem k A
      have sp := liveAtom_span L N k A lA
      have deg' : (cfamily L N k).atoms.degree A = m := deg
      refine mem_insert_of_mem (mem_image_of_mem _ (mem_biUnion.mpr
        ⟨atomAnchor L N k A, mem_nearSites.mpr (by omega), mem_liveAtoms.mpr ⟨deg', rfl, lA⟩⟩))
  have c1 := (card_le_card sub).trans (card_insert_le _ _)
  have c2 : ((((nearSites L y (3*m)).biUnion (liveAtoms L N k m)).image
      (some : _ → Con (cfamily L N k))).card : ℝ) ≤ (2*(3*m : ℕ)+1)*a^m :=
    (Nat.cast_le.mpr card_image_le).trans
      (near_countS y (3*m) _ (by positivity) (oldA m))
  have one : (1:ℝ) ≤ a^m := one_le_pow₀ a1
  have c3 : ((conSet L N k y m).card : ℝ) ≤ (2*(3*m : ℕ)+1)*a^m + 1 := by
    have : ((conSet L N k y m).card : ℝ) ≤ ((((nearSites L y (3*m)).biUnion
        (liveAtoms L N k m)).image (some : _ → Con (cfamily L N k))).card + 1 : ℕ) := by
      exact_mod_cast c1
    push_cast at this ⊢
    push_cast at c2
    linarith
  push_cast at c3
  nlinarith

private def enc {C : Type} {m n : ℕ} (l : ℕ) (c0 : C) :
    ShellIdx C m n → Fin 6 × ℕ × ℕ × C × C
  | .inl _ => (0, l, 0, c0, c0)
  | .inr (.inl (x, Y)) => (1, x.val, 0, Y, c0)
  | .inr (.inr (.inl (k, Y))) => (2, l, k.val, c0, Y)
  | .inr (.inr (.inr (.inl (x, k, Y)))) => (3, x.val, k.val, Y, c0)
  | .inr (.inr (.inr (.inr (.inl (x, k, Y, Y'))))) => (4, x.val, k.val, Y, Y')
  | .inr (.inr (.inr (.inr (.inr (x, k, Y, Y'))))) => (5, x.val, k.val, Y, Y')

private theorem enc_injective {C : Type} {m n : ℕ} (l : ℕ) (c0 : C) :
    Function.Injective (enc (m := m) (n := n) l c0) := by
  intro σ σ' h
  rcases σ with _ | ⟨x, Y⟩ | ⟨κ, Y⟩ | ⟨x, κ, Y⟩ | ⟨x, κ, Y, Y'⟩ | ⟨x, κ, Y, Y'⟩ <;>
    rcases σ' with _ | ⟨x', Z⟩ | ⟨κ', Z⟩ | ⟨x', κ', Z⟩ | ⟨x', κ', Z, Z'⟩ | ⟨x', κ', Z, Z'⟩ <;>
    simp [enc, Fin.val_inj] at h ⊢ <;> exact h

private theorem sp_cases {F : CFamily L} {la : F.atoms.Label → Prop} {x y : ℕ} {Y : Con F}
    (h : Sp F la x y Y) : ∃ A, Y = some A ∧ la A ∧ F.atomLeft A ≤ x ∧ y ≤ F.atomRight A := by
  rcases Y with _ | A
  · exact h.elim
  · exact ⟨A, rfl, h⟩

/-- A label has at most `shellPoly M · a^m` live shell indices of connector
degree `m < M`, if live atoms are counted by `a`. -/
private theorem idx_card {k : ℕ} {a : ℝ} (a1 : 1 ≤ a)
    (oldA : ∀ m z, ((liveAtoms L N k m z).card : ℝ) ≤ a^m)
    {l r nn : ℕ} (hlr : l ≤ r) {m M : ℕ} (hM : m < M)
    (S : Finset (ShellIdx (Con (cfamily L N k)) l nn))
    (hS : ∀ σ ∈ S, LiveIdx (cfamily L N k) (LiveAtom L N k) l r σ ∧
      σ.conDeg (conDeg (cfamily L N k)) = m) :
    (S.card : ℝ) ≤ shellPoly M * a^m := by
  let pairs : Finset (Con (cfamily L N k) × Con (cfamily L N k)) :=
    (range (m+1)).biUnion fun m1 => conSet L N k l m1 ×ˢ conSet L N k r (m - m1)
  let target : Finset (Fin 6 × ℕ × ℕ × Con (cfamily L N k) × Con (cfamily L N k)) :=
    univ ×ˢ Icc (l - 3*M) l ×ˢ range (3*M+1) ×ˢ pairs
  have put : ∀ (kind : Fin 6) (x κ : ℕ) (Y Y' : Con (cfamily L N k)) (m1 : ℕ),
      l ≤ x + 3*M → x ≤ l →
      κ ≤ 3*M → m1 ≤ m → Y ∈ conSet L N k l m1 → Y' ∈ conSet L N k r (m - m1) →
      (kind, x, κ, Y, Y') ∈ target := by
    intro kind x κ Y Y' m1 h1 h2 h3 h4 h5 h6
    simp only [target, pairs, mem_product, mem_univ, mem_Icc, mem_range, mem_biUnion, true_and]
    exact ⟨⟨by omega, h2⟩, by omega, m1, by omega, h5, h6⟩
  have sp := liveAtom_span L N k
  have maps : ∀ σ ∈ S, enc l (none : Con (cfamily L N k)) σ ∈ target := by
    intro σ hσ
    obtain ⟨live, deg⟩ := hS σ hσ
    rcases σ with _ | ⟨x, Y⟩ | ⟨κ, Y⟩ | ⟨x, κ, Y⟩ | ⟨x, κ, Y, Y'⟩ | ⟨x, κ, Y, Y'⟩
    · have deg' : 0 = m := deg
      refine put 0 l 0 none none 0 (by omega) le_rfl (by omega) (by omega)
        (mem_conSet_none k l) ?_
      rw [← deg']
      exact mem_conSet_none k r
    · obtain ⟨A, rfl, lA, h1, h2⟩ := sp_cases live
      have deg' : (cfamily L N k).atoms.degree A = m := deg
      have s := sp A lA
      have := x.isLt
      refine put 1 x.val 0 (some A) none m (by omega) (by omega) (by omega) le_rfl ?_ ?_
      · rw [← deg']
        exact mem_conSet_some lA (by omega) h2
      · rw [Nat.sub_self]
        exact mem_conSet_none k r
    · obtain ⟨A, rfl, lA, h1, h2⟩ := sp_cases live
      have deg' : (cfamily L N k).atoms.degree A = m := deg
      have s := sp A lA
      refine put 2 l κ.val none (some A) 0 (by omega) le_rfl (by omega) (by omega)
        (mem_conSet_none k l) ?_
      rw [Nat.sub_zero, ← deg']
      exact mem_conSet_some lA h1 (by omega)
    · obtain ⟨A, rfl, lA, h1, h2⟩ := sp_cases live
      have deg' : (cfamily L N k).atoms.degree A = m := deg
      have s := sp A lA
      have := x.isLt
      refine put 3 x.val κ.val (some A) none m (by omega) (by omega) (by omega) le_rfl ?_ ?_
      · rw [← deg']
        exact mem_conSet_some lA (by omega) (by omega)
      · rw [Nat.sub_self]
        exact mem_conSet_none k r
    · obtain ⟨A, rfl, lA, h1, h2⟩ := sp_cases live.1
      obtain ⟨B, rfl, lB, h3, h4⟩ := sp_cases live.2
      have deg' : (cfamily L N k).atoms.degree A + (cfamily L N k).atoms.degree B = m := deg
      have s := sp A lA
      have s' := sp B lB
      have := x.isLt
      have e : m - (cfamily L N k).atoms.degree A = (cfamily L N k).atoms.degree B := by omega
      refine put 4 x.val κ.val (some A) (some B) ((cfamily L N k).atoms.degree A) (by omega)
        (by omega) (by omega) (by omega) (mem_conSet_some lA (by omega) h2) ?_
      rw [e]
      exact mem_conSet_some lB h3 (by omega)
    · obtain ⟨A, rfl, lA, h1, h2⟩ := sp_cases live.1
      obtain ⟨B, rfl, lB, h3, h4⟩ := sp_cases live.2
      have deg' : (cfamily L N k).atoms.degree A + (cfamily L N k).atoms.degree B = m := deg
      have s := sp A lA
      have s' := sp B lB
      have := x.isLt
      have e : m - (cfamily L N k).atoms.degree A = (cfamily L N k).atoms.degree B := by omega
      refine put 5 x.val κ.val (some A) (some B) ((cfamily L N k).atoms.degree A) (by omega)
        (by omega) (by omega) (by omega) (mem_conSet_some lA (by omega) h2) ?_
      rw [e]
      exact mem_conSet_some lB h3 (by omega)
  have inj := card_le_card_of_injOn (enc l (none : Con (cfamily L N k))) maps
    (fun _ _ _ _ eq => enc_injective l none eq)
  have a0 : 0 ≤ a := by linarith
  have M1 : (m:ℝ) + 1 ≤ M := by exact_mod_cast hM
  have pairsCard : (pairs.card : ℝ) ≤ M*(6*M+2)^2*a^m := by
    have each (m1 : ℕ) (h1 : m1 ∈ range (m+1)) :
        (((conSet L N k l m1 ×ˢ conSet L N k r (m - m1)).card : ℕ) : ℝ) ≤ (6*M+2)^2*a^m := by
      have le : m1 ≤ m := Nat.lt_succ_iff.mp (mem_range.mp h1)
      have b1 := conSet_card a1 oldA l m1
      have b2 := conSet_card a1 oldA r (m - m1)
      have e1 : (6*(m1:ℝ)+2) ≤ 6*M+2 := by
        have : (m1:ℝ) ≤ m := by exact_mod_cast le
        linarith
      have e2 : (6*((m - m1 : ℕ):ℝ)+2) ≤ 6*M+2 := by
        have : ((m - m1 : ℕ):ℝ) ≤ m := by exact_mod_cast Nat.sub_le m m1
        linarith
      rw [card_product, Nat.cast_mul]
      calc
        _ ≤ ((6*M+2)*a^m1) * ((6*M+2)*a^(m - m1)) :=
          mul_le_mul (b1.trans (mul_le_mul_of_nonneg_right e1 (pow_nonneg a0 _)))
            (b2.trans (mul_le_mul_of_nonneg_right e2 (pow_nonneg a0 _)))
            (Nat.cast_nonneg _) (by positivity)
        _ = (6*M+2)^2*(a^m1*a^(m - m1)) := by ring
        _ = _ := by rw [← pow_add, Nat.add_sub_cancel' le]
    calc
      (pairs.card : ℝ) ≤ ∑ m1 ∈ range (m+1),
          (((conSet L N k l m1 ×ˢ conSet L N k r (m - m1)).card : ℕ) : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := range (m+1))
          (t := fun m1 => conSet L N k l m1 ×ˢ conSet L N k r (m - m1)))
      _ ≤ ∑ _m1 ∈ range (m+1), (6*M+2)^2*a^m := sum_le_sum each
      _ = ((m:ℝ)+1)*((6*M+2)^2*a^m) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring
      _ ≤ M*((6*M+2)^2*a^m) := mul_le_mul_of_nonneg_right M1 (by positivity)
      _ = _ := by ring
  have iccCard : ((Icc (l - 3*M) l).card : ℝ) ≤ 3*M+1 := by
    have : (Icc (l - 3*M) l).card ≤ 3*M+1 := by
      rw [Nat.card_Icc]
      omega
    exact_mod_cast this
  have targetCard : (target.card : ℝ) =
      6 * ((Icc (l - 3*M) l).card * ((3*M+1) * pairs.card)) := by
    simp only [target, card_product, card_univ, Fintype.card_fin, card_range]
    push_cast
    ring
  calc
    (S.card : ℝ) ≤ target.card := by exact_mod_cast inj
    _ = 6 * ((Icc (l - 3*M) l).card * ((3*M+1) * pairs.card)) := targetCard
    _ ≤ 6 * ((3*M+1) * ((3*M+1) * (M*(6*M+2)^2*a^m))) := by
      gcongr
    _ = shellPoly M * a^m := by unfold shellPoly; ring

/-- **Live shells of one principal.** Any label `i` of rotation `k` has at
most `shellPoly (m+1)·sharperBase^m` live shell indices of connector degree
`m`; the bound does not depend on `i` or its degree. -/
theorem live_shell_card_sharper (L N k : ℕ) (i : (cfamily L N k).Label) (m : ℕ) :
    ((liveShellIdx L N k i m).card : ℝ) ≤ shellPoly (m+1) * sharperBase^m := by
  have o := Count.anchor_mem k i
  exact idx_card one_le_sharperBase (fun m z => liveAtom_card_sharper L N k m z)
    (o.1.trans o.2) (Nat.lt_succ_self m) _ (fun σ hσ => (mem_filter.mp hσ).2)

end ImbrieModel.GraphRotation.ConnectorGraded.CountSharper
