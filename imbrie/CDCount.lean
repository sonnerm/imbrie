import imbrie.CDMult
import imbrie.CDConst

/-! # The count of pruned witnesses (paper D)

`valid_enc`: the code of a witness is a valid `PR.Code` for the ranges `M.β`.
`countRun M x`: the pruned witnesses whose root contains the site `x` form a `PR.CountRun`.
**`count_witnesses`**: at most `exp (Ecount N)` witnesses of unique weight `N` contain `x`,
with `Ecount` depending only on the machine's constants. -/

noncomputable section
namespace ImbrieModel.CD
open Finset Real ReserveFunction

variable {M : Params}

/-! ## Validity of the code -/

theorem tipAnchor_le {tp : Tip ID} (h : WTip M tp) : tipAnchor tp ≤ tp.obj.hi := by
  unfold tipAnchor
  split_ifs with hw
  · exact max_le tp.obj.ordered (h.fresh hw).2.2.1
  · exact tp.obj.ordered

theorem stageOf_a (k : ℕ) : stageOf M (M.a k) = k := by
  classical
  have h : ∃ j, M.a j = M.a k := ⟨k, rfl⟩
  unfold stageOf
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact M.mono.injective (Nat.find_spec h)

theorem stBound_enc {k : ℕ} : ∀ {t : Tree ID}, Tree.BirthOK M t → Tree.BirthsBelow (M.a k) t →
    (enc M t).stBound ≤ k
  | .tip _, _, _ => Nat.zero_le _
  | .join _ _, ⟨ha, hb⟩, ⟨ha', hb'⟩ => by
    simp only [enc, PR.Code.stBound]
    exact max_le (stBound_enc ha ha') (stBound_enc hb hb')
  | .birth out _, ⟨⟨j, hj⟩, _, _⟩, ⟨hlt, _⟩ => by
    simp only [enc, PR.Code.stBound]
    rw [← hj, stageOf_a]
    rw [← hj] at hlt
    exact M.mono.lt_iff_lt.mp hlt

theorem le_ceil_succ {n : ℕ} {x : ℝ} (h : (n : ℝ) ≤ x) : n < ⌈x⌉₊ + 1 :=
  Nat.lt_succ_of_le (Nat.cast_le.mp (h.trans (Nat.le_ceil x)))

/-- **The code of a witness is valid** for the ranges `M.β`. -/
theorem valid_enc : ∀ {w : Tree ID}, Loc M w → Tree.BirthOK M w → PR.Valid M.β (enc M w)
  | .tip tp, h, _ => by
    have v := h.valid
    have wt := h.tips tp (by simp [Tree.tips])
    have pos : 1 ≤ tp.weight := by cases v with | tip _ p _ => exact p
    refine ⟨pos, ?_⟩
    change leafCode tp < ⌈exp (M.Cc * tp.weight)⌉₊ + 1
    apply le_ceil_succ
    unfold leafCode
    exact leaf_range v (tipAnchor_ge tp) (tipAnchor_le wt) (by split_ifs <;> omega)
  | .join a b, h, ⟨ha, hb⟩ => by
    refine ⟨valid_enc h.left ha, valid_enc h.right hb, ?_⟩
    rw [weight_enc, weight_enc]
    change _ ≤ ⌈exp (M.Cc * ((min a.weight b.weight : ℕ) : ℝ) ^ alpha M.p)⌉₊ + 1
    have m := mem_plc h
    have hr : rankOf M.toGeometry a b = placementRank m := by
      unfold rankOf; rw [dite_eq_left_of_eq_true (eq_true m)]
    rw [hr]
    have lt := placementRank_lt m
    have nr := node_range (M := M) h.left.valid h.right.valid
    have : (placementRank m : ℕ) < ⌈exp (M.Cc * ((min a.weight b.weight : ℕ) : ℝ) ^ alpha M.p)⌉₊
        + 1 := by
      apply le_ceil_succ
      refine le_trans ?_ nr
      exact_mod_cast lt.le
    simp only [Int.natAbs_natCast]
    omega
  | .birth out t, h, ⟨⟨k, hk⟩, hbel, hok⟩ => by
    have v := h.valid
    refine ⟨valid_enc h.base hok, ?_, ?_, ?_⟩
    · rw [← hk, stageOf_a]
      rw [← hk] at hbel
      exact stBound_enc hok hbel
    · rw [← hk, stageOf_a, weight_enc]
      change k ≤ ⌈M.Cc * (t.weight : ℝ) ^ alpha M.p⌉₊ + 1
      have := stage_range v hk
      have := Nat.cast_le.mp (this.trans (Nat.le_ceil _))
      omega
    · rw [weight_enc]
      change offCode out t.obj < ⌈exp (M.Cc * (t.weight : ℝ) ^ alpha M.p)⌉₊ + 1
      exact le_ceil_succ (birth_range v)

/-- Owner labels relative to the root's left endpoint. -/
def relKey (base : ℤ) (e : Key) : PR.Label := (scale e, lo e - base, hi e - base)

theorem relKey_inj (base : ℤ) : Function.Injective (relKey base) := by
  intro e e' h
  simp only [relKey, Prod.mk.injEq, scale, lo, hi] at h
  exact Prod.ext h.1 (Prod.ext (by linarith [h.2.1]) (by linarith [h.2.2]))

/-- The owner label of a leaf satisfies the box and halo constraints of `PR.IsAssignment`. -/
theorem assign_leaf {w : Tree ID} (h : Wit M w) {tp : Tip ID} (htp : tp ∈ w.tips) :
    1 ≤ (relKey w.obj.lo tp.id.1).1 ∧
    (relKey w.obj.lo tp.id.1).2.1 ≤ (relKey w.obj.lo tp.id.1).2.2 ∧
    (relKey w.obj.lo tp.id.1).2.2 - (relKey w.obj.lo tp.id.1).2.1 ≤
      ((⌈M.d⌉₊ * (relKey w.obj.lo tp.id.1).1 : ℕ) : ℤ) ∧
    (relKey w.obj.lo tp.id.1).2.1 - ((⌈M.H⌉₊ * (relKey w.obj.lo tp.id.1).1 : ℕ) : ℤ) ≤
      tipAnchor tp - w.obj.lo ∧
    tipAnchor tp - w.obj.lo ≤
      (relKey w.obj.lo tp.id.1).2.2 + ((⌈M.H⌉₊ * (relKey w.obj.lo tp.id.1).1 : ℕ) : ℤ) := by
  have wt := h.tips tp htp
  obtain ⟨j, kj⟩ := wt.key
  simp only [relKey]
  have hs : scale tp.id.1 = M.a j := kj.scale
  have ha1 : 1 ≤ M.a j := M.a0.trans (M.mono.monotone (Nat.zero_le j))
  have hord := kj.ordered
  have hsm := kj.small
  push_cast at hsm
  have hd : (M.d : ℝ) * M.a j ≤ (⌈M.d⌉₊ : ℝ) * M.a j :=
    mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
  have hbox : hi tp.id.1 - lo tp.id.1 ≤ ((⌈M.d⌉₊ * scale tp.id.1 : ℕ) : ℤ) := by
    rw [hs]
    have : ((hi tp.id.1 - lo tp.id.1 : ℤ) : ℝ) ≤ ((⌈M.d⌉₊ * M.a j : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  have hH : M.H * (scale tp.id.1 : ℝ) ≤ ((⌈M.H⌉₊ * scale tp.id.1 : ℕ) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
  have halo := wt.halo
  have hanc : lo tp.id.1 - ((⌈M.H⌉₊ * scale tp.id.1 : ℕ) : ℤ) ≤ tipAnchor tp ∧
      tipAnchor tp ≤ hi tp.id.1 + ((⌈M.H⌉₊ * scale tp.id.1 : ℕ) : ℤ) := by
    have h0 : (0 : ℤ) ≤ ((⌈M.H⌉₊ * scale tp.id.1 : ℕ) : ℤ) := Nat.cast_nonneg _
    unfold tipAnchor
    split_ifs with hw
    · obtain ⟨_, _, m1, m2⟩ := wt.fresh hw
      constructor
      · have := le_max_right tp.obj.lo (lo tp.id.1); omega
      · have := max_le m2 hord; omega
    · have o := tp.obj.ordered
      have h1 : ((lo tp.id.1 : ℤ) : ℝ) - ((⌈M.H⌉₊ * scale tp.id.1 : ℕ) : ℝ) ≤ (tp.obj.lo : ℝ) := by
        linarith [halo.1]
      have h2 : (tp.obj.hi : ℝ) ≤ ((hi tp.id.1 : ℤ) : ℝ) + ((⌈M.H⌉₊ * scale tp.id.1 : ℕ) : ℝ) := by
        linarith [halo.2]
      have h1' : lo tp.id.1 - ((⌈M.H⌉₊ * scale tp.id.1 : ℕ) : ℤ) ≤ tp.obj.lo := by exact_mod_cast h1
      have h2' : tp.obj.hi ≤ hi tp.id.1 + ((⌈M.H⌉₊ * scale tp.id.1 : ℕ) : ℤ) := by exact_mod_cast h2
      omega
  refine ⟨by rw [hs]; exact ha1, by omega, by omega, by omega, by omega⟩

theorem root_len_le {w : Tree ID} (h : Wit M w) :
    (w.obj.len : ℝ) ≤ exp (M.Cs * w.weight) := by
  have hm := tree_mass_le_exp h.valid
  have hl : (w.obj.len : ℝ) ≤ w.obj.mass := by exact_mod_cast le_max_left _ _
  have hw : (1 : ℝ) ≤ w.weight := by exact_mod_cast h.valid.weight_pos
  have hr : (w.weight : ℝ) ^ alpha M.p ≤ w.weight := by
    simpa using Real.rpow_le_rpow_of_exponent_le hw (alpha_lt_one M.hp M.hp₂).le
  refine hl.trans (hm.trans (exp_le_exp.mpr ?_))
  exact mul_le_mul_of_nonneg_left hr M.Cs_nonneg

/-! ## Decoding from the code alone -/

/-- The code of some witness. -/
def IsWC (M : Params) (c : PR.Code) : Prop := ∃ w, Wit M w ∧ enc M w = c

open Classical in
/-- Anchors relative to the root, read from the code. -/
def ancOf (M : Params) (c : PR.Code) : List ℤ := if h : IsWC M c then ancList h.choose else []

open Classical in
/-- Root length, read from the code. -/
def lenOf (M : Params) (c : PR.Code) : ℕ := if h : IsWC M c then h.choose.obj.len else 0

theorem ancOf_enc {w : Tree ID} (h : Wit M w) : ancOf M (enc M w) = ancList w := by
  have hc : IsWC M (enc M w) := ⟨w, h, rfl⟩
  unfold ancOf
  rw [dite_eq_left_of_eq_true (eq_true hc)]
  exact (enc_shape hc.choose_spec.1.loc h.loc hc.choose_spec.2).2.2.2

theorem lenOf_enc {w : Tree ID} (h : Wit M w) : lenOf M (enc M w) = w.obj.len := by
  have hc : IsWC M (enc M w) := ⟨w, h, rfl⟩
  unfold lenOf
  rw [dite_eq_left_of_eq_true (eq_true hc)]
  exact (enc_shape hc.choose_spec.1.loc h.loc hc.choose_spec.2).1

def relOwn (w : Tree ID) : List PR.Label := (ownList w).map (relKey w.obj.lo)

theorem relOwn_getD (w : Tree ID) {i : ℕ} (hi : i < w.tipList.length) :
    (relOwn w).getD i (0, 0, 0) = relKey w.obj.lo w.tipList[i].id.1 := by
  have hl : i < (relOwn w).length := by simpa [relOwn, ownList] using hi
  rw [List.getD_eq_getElem _ _ hl]
  simp [relOwn, ownList]

/-- The pruned witnesses whose root contains the site `x`. -/
abbrev Cert (M : Params) (x : ℤ) : Type := {w : Tree ID // Wit M w ∧ w.obj.lo ≤ x ∧ x ≤ w.obj.hi}

theorem uweight_eq_unique (w : Tree ID) {n : ℕ} (hn : n = w.tipList.length) :
    uweight w.tips = PR.uniqueWeight (fun i : Fin n => (relOwn w).getD i (0, 0, 0)) := by
  classical
  subst hn
  have himg : (univ.image fun i : Fin w.tipList.length => (relOwn w).getD i (0, 0, 0)) =
      (owners w.tips).image (relKey w.obj.lo) := by
    ext L
    simp only [mem_image, mem_univ, true_and, owners]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨w.tipList[i].id.1, ⟨w.tipList[i], ?_, rfl⟩, (relOwn_getD w i.2).symm⟩
      exact Tree.mem_tipList.mp (List.getElem_mem _)
    · rintro ⟨e, ⟨tp, htp, rfl⟩, rfl⟩
      obtain ⟨i, hi, hti⟩ := List.mem_iff_getElem.mp (Tree.mem_tipList.mpr htp)
      exact ⟨⟨i, hi⟩, by rw [relOwn_getD w hi, hti]⟩
  unfold PR.uniqueWeight uweight
  rw [himg, sum_image (fun e _ e' _ h => relKey_inj _ h)]
  rfl

/-- **The witnesses form a `PR.CountRun`.** -/
def countRun (M : Params) (x : ℤ) : PR.CountRun (Cert M x) where
  β := M.β
  Ks_mono := bounds_Ks_mono (by linarith [M.one_le_Cc]) (alpha_pos M.hp).le
  code T := enc M T.1
  valid T := valid_enc T.2.1.loc T.2.1.births
  nl c := (ancOf M c).length
  nl_le c := by
    by_cases hc : IsWC M c
    · obtain ⟨w, hw, rfl⟩ := hc
      rw [ancOf_enc hw, ancList_length, weight_enc]
      exact hw.valid.tipList_length
    · simp [ancOf, hc]
  anc c i := (ancOf M c).getD i 0
  mult c z := by
    by_cases hc : IsWC M c
    · obtain ⟨w, hw, rfl⟩ := hc
      have key : ∀ l : List ℤ, l = ancList w →
          (univ.filter fun i : Fin l.length => l.getD i 0 = z).card ≤ 3 := by
        rintro l rfl; exact mult_anc hw z
      exact key _ (ancOf_enc hw)
    · have key : ∀ l : List ℤ, l = [] →
          (univ.filter fun i : Fin l.length => l.getD i 0 = z).card ≤ 3 := by
        rintro l rfl; simp
      exact key _ (by simp [ancOf, hc])
  own T i := (relOwn T.1).getD i (0, 0, 0)
  H := ⌈M.H⌉₊
  Cd := ⌈M.d⌉₊
  assign T := by
    have key : ∀ l : List ℤ, l = ancList T.1 →
        PR.IsAssignment l.length (fun i => l.getD i 0) ⌈M.H⌉₊ ⌈M.d⌉₊
          (fun i => (relOwn T.1).getD i (0, 0, 0)) := by
      rintro l rfl i
      beta_reduce
      have hi : (i : ℕ) < T.1.tipList.length := by simpa [ancList_length] using i.2
      rw [ancList_getD _ hi, relOwn_getD _ hi]
      exact assign_leaf T.2.1 (Tree.mem_tipList.mp (List.getElem_mem hi))
    exact key _ (ancOf_enc T.2.1)
  N T := uweight T.1.tips
  N_eq T := uweight_eq_unique T.1 (by rw [ancOf_enc T.2.1, ancList_length])
  Bp := ⌈M.Bc⌉₊
  budget T := by
    have h := T.2.1.budget
    have hc : M.Bc * (uweight T.1.tips : ℝ) ≤ (⌈M.Bc⌉₊ : ℝ) * uweight T.1.tips :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
    rw [weight_enc]
    exact_mod_cast h.trans hc
  len c := lenOf M c
  Ct := M.Cs
  Ct_nonneg := M.Cs_nonneg
  root_len c := by
    by_cases hc : IsWC M c
    · obtain ⟨w, hw, rfl⟩ := hc
      rw [lenOf_enc hw, weight_enc]
      exact root_len_le hw
    · simp only [lenOf, hc, dite_false, Nat.cast_zero]
      positivity
  shift T := T.1.obj.lo - x
  site T := by
    rw [lenOf_enc T.2.1]
    have h := object_length T.1.obj
    obtain ⟨_, h1, h2⟩ := T.2
    omega
  determined T T' hc ho hs := by
    have hlo : T.1.obj.lo = T'.1.obj.lo := by simpa using hs
    have sh := enc_shape T.2.1.loc T'.2.1.loc hc
    have hlen : T.1.tipList.length = T'.1.tipList.length := by
      rw [← ancList_length, ← ancList_length, sh.2.2.2]
    have hown : ownList T.1 = ownList T'.1 := by
      apply List.ext_getElem (by simpa [ownList] using hlen)
      intro i h1 h2
      have hi : i < T.1.tipList.length := by simpa [ownList] using h1
      have hi' : i < T'.1.tipList.length := by simpa [ownList] using h2
      have e := ho i (by rw [ancOf_enc T.2.1, ancList_length]; exact hi)
      rw [relOwn_getD _ hi, relOwn_getD _ hi', hlo] at e
      simpa [ownList] using relKey_inj _ e
    exact Subtype.ext (enc_inj T.2.1.loc T'.2.1.loc hc hlo hown)

/-! ## The count -/

/-- Lift a finite set of witnesses containing `x` to `Cert M x`. -/
theorem lift_finset (x : ℤ) {N : ℕ} (S : Finset (Tree ID))
    (hS : ∀ w ∈ S, Wit M w ∧ w.obj.lo ≤ x ∧ x ≤ w.obj.hi ∧ uweight w.tips = N) :
    ∃ 𝒯 : Finset (Cert M x), 𝒯.card = S.card ∧ ∀ T ∈ 𝒯, (countRun M x).N T = N := by
  classical
  refine ⟨S.attach.map ⟨fun w => ⟨w.1, (hS w.1 w.2).1, (hS w.1 w.2).2.1, (hS w.1 w.2).2.2.1⟩,
    fun a b h => Subtype.ext (by simpa using h)⟩, by simp, ?_⟩
  intro T hT
  obtain ⟨w, _, rfl⟩ := mem_map.mp hT
  exact (hS w.1 w.2).2.2.2

/-- **Count of pruned witnesses (paper D).** For every site `x` and `N ≥ 1`, a finite set of
witnesses of unique weight `N` whose root contains `x` has at most `exp (Ecount N)` elements;
`Ecount` depends only on the machine's constants. -/
theorem count_witnesses (hα : alpha M.p < 1 / 2) (x : ℤ) {N : ℕ} (hN : 1 ≤ N)
    (S : Finset (Tree ID))
    (hS : ∀ w ∈ S, Wit M w ∧ w.obj.lo ≤ x ∧ x ≤ w.obj.hi ∧ uweight w.tips = N) :
    (S.card : ℝ) ≤ exp (M.Ecount * N) := by
  classical
  obtain ⟨𝒯, hc, hN'⟩ := lift_finset x S hS
  have h := (countRun M x).count_exp (M.Ecode_nonneg hα) (M.codes_le hα) 𝒯 hN
  rw [filter_true_of_mem hN', hc] at h
  exact h

/-- The witnesses of weight `N` containing `x` form a finite set. -/
theorem witnesses_finite (hα : alpha M.p < 1 / 2) (x : ℤ) (N : ℕ) :
    {w : Tree ID | Wit M w ∧ w.obj.lo ≤ x ∧ x ≤ w.obj.hi ∧ uweight w.tips = N}.Finite := by
  by_contra hinf
  obtain ⟨k, hk⟩ := exists_nat_gt (exp (M.Ecount * N) + 1)
  obtain ⟨S, hSsub, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf k
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    obtain ⟨w, hw⟩ : S.Nonempty := by
      have e0 := exp_pos (M.Ecount * ((0 : ℕ) : ℝ))
      have : (0 : ℝ) < k := by linarith
      rw [← card_pos, hScard]; exact_mod_cast this
    have := (hSsub hw).1.one_le_N
    rw [(hSsub hw).2.2.2] at this
    omega
  · have := count_witnesses hα x hpos S (fun w hw => hSsub hw)
    rw [hScard] at this
    linarith

end ImbrieModel.CD
