import imbrie.CDWitness
import imbrie.CDPlacement

/-! # The code of a pruned witness (paper D.1–D.3)

`enc M w : PR.Code` records the shape of a witness, leaf weights, and the geometry relative
to the root:

* a leaf: weight, and `leafCode` = (type, length, requirement, anchor offset);
* a binary node: the rank of the relative offset among the retained placements
  (`CDPlacement.placements`, cutoffs from the two subtree weights);
* a birth: the stage index of its tag and `offCode` = (left extension, right extension, tag).

`enc_shape`: the code determines the root's length, requirement, type and the anchors of the
leaves relative to the root. `enc_inj`: the code, the root's left endpoint and the owners of
the leaves (in preorder) determine the witness. -/

noncomputable section
namespace ImbrieModel.CD

namespace Tree
variable {κ : Type*}

/-- Leaves in preorder. -/
def tipList : Tree κ → List (Tip κ)
  | .tip t => [t]
  | .join a b => a.tipList ++ b.tipList
  | .birth _ t => t.tipList

theorem mem_tipList [DecidableEq κ] {t : Tree κ} {tp : Tip κ} : tp ∈ t.tipList ↔ tp ∈ t.tips := by
  induction t with
  | tip t => simp [tipList, tips]
  | join a b ha hb => simp [tipList, tips, ha, hb]
  | birth o u hu => simpa [tipList, tips] using hu

end Tree

/-- The anchor of a leaf: a fresh leaf is anchored at its first site in the owner's box, a
processed terminal at its left endpoint. -/
def tipAnchor (tp : Tip ID) : ℤ := if tp.obj.wait then max tp.obj.lo (lo tp.id.1) else tp.obj.lo

/-- Anchors relative to the root's left endpoint, in preorder. -/
def ancList (w : Tree ID) : List ℤ := w.tipList.map (fun tp => tipAnchor tp - w.obj.lo)

/-- Owners of the leaves, in preorder. -/
def ownList (w : Tree ID) : List Key := w.tipList.map (fun tp => tp.id.1)

def leafCode (tp : Tip ID) : ℕ :=
  Nat.pair (if tp.obj.wait then 1 else 0)
    (Nat.pair tp.obj.len (Nat.pair tp.obj.req (tipAnchor tp - tp.obj.lo).toNat))

def offCode (out t : Object) : ℕ :=
  Nat.pair (t.lo - out.lo).toNat (Nat.pair (out.hi - t.hi).toNat out.req)

open Classical in
/-- The stage index of a tag (`0` if the tag is not a scale). -/
def stageOf (M : Params) (r : ℕ) : ℕ := if h : ∃ k, M.a k = r then Nat.find h else 0

/-- The retained placements of `b` relative to `a`. -/
def plc (g : Geometry) (a b : Tree ID) : Finset ℤ :=
  placements a.obj.len b.obj.len (gapCut g a.weight b.weight) (containCut g a.weight b.weight)

open Classical in
def rankOf (g : Geometry) (a b : Tree ID) : ℤ :=
  if h : b.obj.lo - a.obj.lo ∈ plc g a b then placementRank h else 0

def enc (M : Params) : Tree ID → PR.Code
  | .tip tp => .leaf tp.weight (leafCode tp)
  | .join a b => .node (enc M a) (enc M b) (rankOf M.toGeometry a b)
  | .birth out t => .birth (stageOf M out.req) (offCode out t.obj) (enc M t)

theorem weight_enc (M : Params) (w : Tree ID) : (enc M w).weight = w.weight := by
  induction w with
  | tip tp => rfl
  | join a b ha hb => simp [enc, PR.Code.weight, Tree.weight, ha, hb]
  | birth o u hu => simpa [enc, PR.Code.weight, Tree.weight] using hu

/-- The local properties used by decoding. -/
structure Loc (M : Params) (w : Tree ID) : Prop where
  valid : w.Valid M.toGeometry
  reduced : Tree.Reduced w
  tips : ∀ tp ∈ w.tips, WTip M tp

theorem Wit.loc {M : Params} {w : Tree ID} (h : Wit M w) : Loc M w :=
  ⟨h.valid, h.reduced, h.tips⟩


theorem Loc.left {M : Params} {a b : Tree ID} (h : Loc M (.join a b)) : Loc M a := by
  refine ⟨?_, h.reduced.1, fun tp htp => h.tips tp (by simp [Tree.tips, htp])⟩
  cases h.valid with
  | join va _ _ _ => exact va

theorem Loc.right {M : Params} {a b : Tree ID} (h : Loc M (.join a b)) : Loc M b := by
  refine ⟨?_, h.reduced.2.1, fun tp htp => h.tips tp (by simp [Tree.tips, htp])⟩
  cases h.valid with
  | join _ vb _ _ => exact vb

theorem Loc.base {M : Params} {out : Object} {t : Tree ID} (h : Loc M (.birth out t)) :
    Loc M t := by
  refine ⟨?_, h.reduced, fun tp htp => h.tips tp (by simp [Tree.tips, htp])⟩
  cases h.valid with
  | birth vb _ _ _ _ _ _ => exact vb

theorem plc_inj {l₁ l₂ g c l₁' l₂' g' c' d d' : ℤ} (m : d ∈ placements l₁ l₂ g c)
    (m' : d' ∈ placements l₁' l₂' g' c') (h1 : l₁ = l₁') (h2 : l₂ = l₂') (h3 : g = g')
    (h4 : c = c') (e : placementRank m = placementRank m') : d = d' := by
  subst h1 h2 h3 h4
  have := placementDecode_rank m
  rw [e, placementDecode_rank m'] at this
  exact (Option.some.inj this).symm

theorem obj_eq {a b : Object} (hlo : a.lo = b.lo) (hhi : a.hi = b.hi) (hr : a.req = b.req)
    (hw : a.wait = b.wait) : a = b := by
  obtain ⟨l, h, o, r, w⟩ := a
  obtain ⟨l', h', o', r', w'⟩ := b
  simp only at hlo hhi hr hw
  subst hlo hhi hr hw
  rfl

theorem tipAnchor_ge (tp : Tip ID) : tp.obj.lo ≤ tipAnchor tp := by
  unfold tipAnchor
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem ancList_join (a b : Tree ID) :
    ancList (.join a b) = (ancList a).map (· + (a.obj.lo - min a.obj.lo b.obj.lo)) ++
      (ancList b).map (· + (b.obj.lo - min a.obj.lo b.obj.lo)) := by
  simp only [ancList, Tree.tipList, List.map_append, List.map_map, Tree.obj, Object.join]
  congr 1 <;> apply List.map_congr_left <;> intro tp _ <;> simp only [Function.comp] <;> ring

theorem ancList_birth (out : Object) (t : Tree ID) :
    ancList (.birth out t) = (ancList t).map (· + (t.obj.lo - out.lo)) := by
  simp only [ancList, Tree.tipList, List.map_map, Tree.obj]
  apply List.map_congr_left; intro tp _; simp only [Function.comp]; ring

theorem ancList_tip (tp : Tip ID) : ancList (.tip tp) = [tipAnchor tp - tp.obj.lo] := by
  simp [ancList, Tree.tipList, Tree.obj]

theorem ownList_join (a b : Tree ID) : ownList (.join a b) = ownList a ++ ownList b := by
  simp [ownList, Tree.tipList]

/-- The relative offset of a retained join is a retained placement. -/
theorem mem_plc {M : Params} {a b : Tree ID} (h : Loc M (.join a b)) :
    b.obj.lo - a.obj.lo ∈ plc M.toGeometry a b := by
  have va : a.Valid M.toGeometry := h.left.valid
  have vb : b.Valid M.toGeometry := h.right.valid
  have legal : Object.Legal M.toGeometry a.obj b.obj := by
    cases h.valid with
    | join _ _ _ l => exact l
  obtain ⟨_, _, n1, n2⟩ := h.reduced
  have hRJ : RetainedJoin a.obj b.obj := by
    refine ⟨fun h1 h2 h3 => ?_, fun h1 h2 h3 => ?_⟩
    · by_contra hc
      exact n1 ⟨⟨h1, h2⟩, h3, by omega⟩
    · by_contra hc
      exact n2 ⟨⟨h1, h2⟩, h3, by omega⟩
  obtain ⟨hgap, hcont⟩ := cutoff_bounds va vb legal
  have hr := retained_of_legal legal hRJ hgap hcont
  have := PR.retained_window (by exact_mod_cast a.obj.len_pos)
    (by exact_mod_cast b.obj.len_pos) (gapCut_nonneg _ _ _)
    (containCut_nonneg _ _ _) hr
  unfold plc placements
  exact Finset.mem_filter.mpr ⟨this, hr⟩

theorem join_off {M : Params} {a b a' b' : Tree ID} (h : Loc M (.join a b))
    (h' : Loc M (.join a' b')) (la : a.obj.len = a'.obj.len) (lb : b.obj.len = b'.obj.len)
    (wa : a.weight = a'.weight) (wb : b.weight = b'.weight)
    (e : rankOf M.toGeometry a b = rankOf M.toGeometry a' b') :
    b.obj.lo - a.obj.lo = b'.obj.lo - a'.obj.lo := by
  have m := mem_plc h
  have m' := mem_plc h'
  unfold rankOf at e
  simp only [m, m', ↓reduceDIte] at e
  have e' := Nat.cast_injective e
  unfold plc at m m'
  exact plc_inj m m' (by exact_mod_cast la) (by exact_mod_cast lb) (by rw [wa, wb])
    (by rw [wa, wb]) e'

/-- **Decoding the shape**: the code determines the root's length, requirement and type, and
the leaf anchors relative to the root. -/
theorem enc_shape {M : Params} {w w' : Tree ID} (h : Loc M w) (h' : Loc M w')
    (e : enc M w = enc M w') :
    w.obj.len = w'.obj.len ∧ w.obj.req = w'.obj.req ∧ w.obj.wait = w'.obj.wait ∧
      ancList w = ancList w' := by
  induction w generalizing w' with
  | tip tp =>
    cases w' with
    | join _ _ => simp [enc] at e
    | birth _ _ => simp [enc] at e
    | tip tp' =>
      simp only [enc, PR.Code.leaf.injEq] at e
      obtain ⟨_, e⟩ := e
      unfold leafCode at e
      rw [Nat.pair_eq_pair, Nat.pair_eq_pair, Nat.pair_eq_pair] at e
      obtain ⟨hw, hl, hr, ha⟩ := e
      have g1 := tipAnchor_ge tp
      have g2 := tipAnchor_ge tp'
      have hw' : tp.obj.wait = tp'.obj.wait := by
        revert hw; cases tp.obj.wait <;> cases tp'.obj.wait <;> simp
      refine ⟨hl, hr, hw', ?_⟩
      have : tipAnchor tp - tp.obj.lo = tipAnchor tp' - tp'.obj.lo := by omega
      rw [ancList_tip, ancList_tip, this]
  | join a b iha ihb =>
    cases w' with
    | tip _ => simp [enc] at e
    | birth _ _ => simp [enc] at e
    | join a' b' =>
      simp only [enc, PR.Code.node.injEq] at e
      obtain ⟨ea, eb, er⟩ := e
      obtain ⟨la, ra, wa, aa⟩ := iha h.left h'.left ea
      obtain ⟨lb, rb, wb, ab⟩ := ihb h.right h'.right eb
      have d := join_off h h' la lb
        ((weight_enc M a).symm.trans ((congrArg PR.Code.weight ea).trans (weight_enc M a')))
        ((weight_enc M b).symm.trans ((congrArg PR.Code.weight eb).trans (weight_enc M b'))) er
      have oa := object_length a.obj
      have ob := object_length b.obj
      have oa' := object_length a'.obj
      have ob' := object_length b'.obj
      have hlo : min a.obj.lo b.obj.lo - a.obj.lo = min a'.obj.lo b'.obj.lo - a'.obj.lo := by
        rw [← min_sub_sub_right, ← min_sub_sub_right, sub_self, sub_self, d]
      have hhi : max a.obj.hi b.obj.hi - a.obj.lo = max a'.obj.hi b'.obj.hi - a'.obj.lo := by
        rw [← max_sub_sub_right, ← max_sub_sub_right]
        have ha : a.obj.hi - a.obj.lo = a'.obj.hi - a'.obj.lo := by
          have : (a.obj.len : ℤ) = a'.obj.len := congrArg Nat.cast la; linarith
        have hb : b.obj.hi - a.obj.lo = b'.obj.hi - a'.obj.lo := by
          have : (b.obj.len : ℤ) = b'.obj.len := congrArg Nat.cast lb; linarith
        rw [ha, hb]
      refine ⟨?_, ?_, rfl, ?_⟩
      · have h1 : ((a.obj.join b.obj).len : ℤ) = max a.obj.hi b.obj.hi - min a.obj.lo b.obj.lo + 1 :=
          object_length (a.obj.join b.obj)
        have h2 : ((a'.obj.join b'.obj).len : ℤ) = max a'.obj.hi b'.obj.hi - min a'.obj.lo b'.obj.lo + 1 :=
          object_length (a'.obj.join b'.obj)
        have heq : ((a.obj.join b.obj).len : ℤ) = (a'.obj.join b'.obj).len := by linarith
        exact_mod_cast heq
      · show max a.obj.req b.obj.req = max a'.obj.req b'.obj.req
        rw [ra, rb]
      · rw [ancList_join, ancList_join, aa, ab]
        have s1 : a.obj.lo - min a.obj.lo b.obj.lo = a'.obj.lo - min a'.obj.lo b'.obj.lo := by
          linarith
        have s2 : b.obj.lo - min a.obj.lo b.obj.lo = b'.obj.lo - min a'.obj.lo b'.obj.lo := by
          linarith
        rw [s1, s2]
  | birth out t ih =>
    cases w' with
    | tip _ => simp [enc] at e
    | join _ _ => simp [enc] at e
    | birth out' t' =>
      simp only [enc, PR.Code.birth.injEq] at e
      obtain ⟨_, eo, et⟩ := e
      unfold offCode at eo
      rw [Nat.pair_eq_pair, Nat.pair_eq_pair] at eo
      obtain ⟨e1, e2, e3⟩ := eo
      obtain ⟨lt, rt, wt, ant⟩ := ih h.base h'.base et
      have vo : out.lo ≤ t.obj.lo ∧ t.obj.hi ≤ out.hi ∧ out.wait = false := by
        cases h.valid with
        | birth _ _ p l hh _ _ => exact ⟨l, hh, p⟩
      have vo' : out'.lo ≤ t'.obj.lo ∧ t'.obj.hi ≤ out'.hi ∧ out'.wait = false := by
        cases h'.valid with
        | birth _ _ p l hh _ _ => exact ⟨l, hh, p⟩
      have o1 := object_length out
      have o2 := object_length out'
      have o3 := object_length t.obj
      have o4 := object_length t'.obj
      refine ⟨?_, e3, ?_, ?_⟩
      · show out.len = out'.len
        omega
      · show out.wait = out'.wait
        rw [vo.2.2, vo'.2.2]
      · rw [ancList_birth, ancList_birth, ant]
        have : t.obj.lo - out.lo = t'.obj.lo - out'.lo := by omega
        rw [this]

/-- **Decoding the witness**: code, left endpoint of the root and leaf owners determine it. -/
theorem enc_inj {M : Params} {w w' : Tree ID} (h : Loc M w) (h' : Loc M w')
    (e : enc M w = enc M w') (hlo : w.obj.lo = w'.obj.lo) (ho : ownList w = ownList w') :
    w = w' := by
  induction w generalizing w' with
  | tip tp =>
    cases w' with
    | join _ _ => simp [enc] at e
    | birth _ _ => simp [enc] at e
    | tip tp' =>
      simp only [enc, PR.Code.leaf.injEq] at e
      obtain ⟨hwt, e⟩ := e
      unfold leafCode at e
      rw [Nat.pair_eq_pair, Nat.pair_eq_pair, Nat.pair_eq_pair] at e
      obtain ⟨hw, hl, hr, -⟩ := e
      have hw' : tp.obj.wait = tp'.obj.wait := by
        revert hw; cases tp.obj.wait <;> cases tp'.obj.wait <;> simp
      have hlo' : tp.obj.lo = tp'.obj.lo := hlo
      have o1 := object_length tp.obj
      have o2 := object_length tp'.obj
      have hobj : tp.obj = tp'.obj := obj_eq hlo' (by omega) hr hw'
      have ho1 : tp.id.1 = tp'.id.1 := by simpa [ownList, Tree.tipList] using ho
      have ft := h.tips tp (by simp [Tree.tips])
      have ft' := h'.tips tp' (by simp [Tree.tips])
      have ho2 : tp.id.2 = tp'.id.2 := by
        cases hwv : tp.obj.wait
        · rw [ft.term hwv, ft'.term (by rw [← hw']; exact hwv), hobj]
        · rw [(ft.fresh hwv).1, (ft'.fresh (by rw [← hw']; exact hwv)).1]
      have hid : tp.id = tp'.id := Prod.ext ho1 ho2
      have hwt' : tp.weight = tp'.weight := hwt
      show Tree.tip tp = Tree.tip tp'
      congr 1
      cases tp
      cases tp'
      simp only at hid hobj hwt'
      subst hid hobj hwt'
      rfl
  | join a b iha ihb =>
    cases w' with
    | tip _ => simp [enc] at e
    | birth _ _ => simp [enc] at e
    | join a' b' =>
      simp only [enc, PR.Code.node.injEq] at e
      obtain ⟨ea, eb, er⟩ := e
      obtain ⟨la, ra, wa, aa⟩ := enc_shape h.left h'.left ea
      obtain ⟨lb, rb, wb, ab⟩ := enc_shape h.right h'.right eb
      have d := join_off h h' la lb
        ((weight_enc M a).symm.trans ((congrArg PR.Code.weight ea).trans (weight_enc M a')))
        ((weight_enc M b).symm.trans ((congrArg PR.Code.weight eb).trans (weight_enc M b'))) er
      have hlo_rel : min a.obj.lo b.obj.lo - a.obj.lo = min a'.obj.lo b'.obj.lo - a'.obj.lo := by
        rw [← min_sub_sub_right, ← min_sub_sub_right, sub_self, sub_self, d]
      have hlo' : min a.obj.lo b.obj.lo = min a'.obj.lo b'.obj.lo := hlo
      have hal : a.obj.lo = a'.obj.lo := by linarith
      have hbl : b.obj.lo = b'.obj.lo := by linarith
      rw [ownList_join, ownList_join] at ho
      have hlen : (ownList a).length = (ownList a').length := by
        have : (ancList a).length = (ancList a').length := by rw [aa]
        simpa [ancList, ownList] using this
      obtain ⟨oa, ob⟩ := List.append_inj ho hlen
      rw [iha h.left h'.left ea hal oa, ihb h.right h'.right eb hbl ob]
  | birth out t ih =>
    cases w' with
    | tip _ => simp [enc] at e
    | join _ _ => simp [enc] at e
    | birth out' t' =>
      simp only [enc, PR.Code.birth.injEq] at e
      obtain ⟨_, eo, et⟩ := e
      unfold offCode at eo
      rw [Nat.pair_eq_pair, Nat.pair_eq_pair] at eo
      obtain ⟨e1, e2, e3⟩ := eo
      have vo : out.lo ≤ t.obj.lo ∧ t.obj.hi ≤ out.hi ∧ out.wait = false := by
        cases h.valid with
        | birth _ _ p l hh _ _ => exact ⟨l, hh, p⟩
      have vo' : out'.lo ≤ t'.obj.lo ∧ t'.obj.hi ≤ out'.hi ∧ out'.wait = false := by
        cases h'.valid with
        | birth _ _ p l hh _ _ => exact ⟨l, hh, p⟩
      have hlo1 : out.lo = out'.lo := hlo
      have htl : t.obj.lo = t'.obj.lo := by omega
      have ownt : ownList t = ownList t' := by simpa [ownList, Tree.tipList] using ho
      have ht := ih h.base h'.base et htl ownt
      subst ht
      have : out = out' := obj_eq hlo1 (by omega) e3 (by rw [vo.2.2, vo'.2.2])
      rw [this]

end ImbrieModel.CD
