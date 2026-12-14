import imbrie.QAEncoderGeometry
import imbrie.QPT2Cover
import imbrie.QPBXMEx
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXEncG
import imbrie.QPBXTCLinkCore
import imbrie.QUBxTree
import imbrie.QUY1Tree

/-! Encoding rotation positions in the tree coordinates. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPT2Cover QPBXM QPBXT QPBXTC
open QPBXEncG QPBXTCLink QUBxTree QUY1Tree

namespace QAEncoder
namespace Coordinates

private abbrev Path := List ℕ
private abbrev Region := Set Path
variable {L : ℕ} {root : AT} {cut : Note L → Bool} {cls : Path → Prop}
variable {R X Y : Region}

private def Cone (p : Path) : Region := {v | p <+: v}
private def headRegion (p : Path) : Region := Cone (p ++ [0]) ∪ Cone (p ++ [1])
private def Apart (X Y : Region) := ∀ x ∈ X, ∀ y ∈ Y, ¬ x <+: y
private structure Split (R X Y : Region) : Prop where
  left : X ⊆ R
  right : Y ⊆ R
  lr : Apart X Y
  rl : Apart Y X

private theorem cone_apart (p : Path) {i j : ℕ} (hij : i ≠ j) :
    Apart (Cone (p ++ [i])) (Cone (p ++ [j])) := by
  intro x hx y hy h
  have hx' : p ++ [i] <+: x := hx
  have hy' : p ++ [j] <+: y := hy
  have he := (List.prefix_of_prefix_length_le (hx'.trans h) hy' (by simp)).eq_of_length (by simp)
  exact hij (by simpa using he)

private theorem cone_sub (p : Path) (i : ℕ) : Cone (p ++ [i]) ⊆ Cone p :=
  fun _ h => (List.prefix_append _ _).trans h

private theorem split2 (p : Path) : Split (Cone p) (Cone (p ++ [0])) (Cone (p ++ [1])) :=
  ⟨cone_sub p _, cone_sub p _, cone_apart _ (by decide), cone_apart _ (by decide)⟩

private theorem splitFork (p : Path) : Split (headRegion p) (Cone (p ++ [0])) (Cone (p ++ [1])) :=
  ⟨Set.subset_union_left, Set.subset_union_right, cone_apart _ (by decide), cone_apart _ (by decide)⟩

private theorem split3 (p : Path) : Split (Cone p) (headRegion p) (Cone (p ++ [2])) := by
  refine ⟨Set.union_subset (cone_sub p _) (cone_sub p _), cone_sub p _, ?_, ?_⟩
  · rintro x (hx | hx) y hy
    · exact cone_apart p (i := 0) (j := 2) (by decide) x hx y hy
    · exact cone_apart p (i := 1) (j := 2) (by decide) x hx y hy
  · rintro x hx y (hy | hy)
    · exact cone_apart p (i := 2) (j := 0) (by decide) x hx y hy
    · exact cone_apart p (i := 2) (j := 1) (by decide) x hx y hy

private def Rot (a : LEx L) (p : Path) :=
  ∃ V S z z' b, atP a p = some (.un (.conj V) S z z' b)

private def Tracks (root : AT) (cut : Note L → Bool) (R : Region) (a : LEx L) : Prop :=
  ∃ f : Path → Path, (∀ p, Rot a p → f p ∈ R ∧ Aligned root cut a p (f p)) ∧
    ∀ p, Rot a p → ∀ q, Rot a q → f p <+: f q → p <+: q ∨ q <+: p

private theorem aligned_congr {a b : LEx L} {p q v : Path}
    (h : atP a p = atP b q) : Aligned root cut a p v ↔ Aligned root cut b q v := by
  unfold Aligned
  rw [h]

private theorem rot_congr {a b : LEx L} {p q : Path}
    (h : atP a p = atP b q) : Rot a p ↔ Rot b q := by
  unfold Rot
  rw [h]

private theorem prefix_cons {p q : Path} (k : ℕ) (h : p <+: q ∨ q <+: p) :
    k :: p <+: k :: q ∨ k :: q <+: k :: p := by
  rcases h with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact Or.inl ⟨r, congrArg (k :: ·) hr⟩
  · exact Or.inr ⟨r, congrArg (k :: ·) hr⟩

private theorem opaque_fit (e : TEx L) : Tracks root cut R (.opq e) := by
  have h : ∀ p, ¬ Rot (.opq e) p := by
    rintro p ⟨_, _, _, _, _, he⟩
    cases p <;> cases he
  exact ⟨fun _ => [], fun p hp => (h p hp).elim, fun p hp => (h p hp).elim⟩

private theorem unary {a : LEx L} {k : UKind L} {S : Finset (Fin L)} {z z' : Config L}
    (h : Tracks root cut X a) (hX : X ⊆ R) (v : Path)
    (hv : Rot (.un k S z z' a) [] → v ∈ R ∧ Aligned root cut (.un k S z z' a) [] v) :
    Tracks root cut R (.un k S z z' a) := by
  obtain ⟨f, h1, h2⟩ := h
  let g : Path → Path := fun p => match p with | [] => v | _ :: t => f t
  have sel (p : Path) (hp : Rot (.un k S z z' a) p) (hn : p ≠ []) :
      p = 0 :: p.tail ∧ Rot a p.tail ∧ g p = f p.tail := by
    cases p with
    | nil => exact (hn rfl).elim
    | cons i p =>
      cases i with
      | zero => exact ⟨rfl, hp, rfl⟩
      | succ => obtain ⟨_, _, _, _, _, he⟩ := hp; cases he
  refine ⟨g, ?_, ?_⟩
  · intro p hp
    by_cases hn : p = []
    · subst p; exact hv hp
    obtain ⟨he, hr, hg⟩ := sel p hp hn
    have hat : atP (.un k S z z' a) p = atP a p.tail := by rw [he]; rfl
    rw [hg]
    exact ⟨hX (h1 _ hr).1, (aligned_congr hat).mpr (h1 _ hr).2⟩
  · intro p hp q hq hpq
    by_cases hn : p = []
    · subst p; exact Or.inl List.nil_prefix
    by_cases hn' : q = []
    · subst q; exact Or.inr List.nil_prefix
    obtain ⟨he, hr, hg⟩ := sel p hp hn
    obtain ⟨he', hr', hg'⟩ := sel q hq hn'
    rw [hg, hg'] at hpq
    have hh := prefix_cons 0 (h2 _ hr _ hr' hpq)
    rwa [← he, ← he'] at hh

private theorem branch {m : ℕ} (c : ℝ) (S₀ : Finset (Fin L)) (z₀ z₀' : Config L)
    (a : LEx L) (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L) (as : Fin m → LEx L)
    (W : Fin (m+1) → Region) (hw : ∀ k, W k ⊆ R)
    (hd : ∀ i j, i ≠ j → Apart (W i) (W j))
    (hh : ∀ k, Tracks root cut (W k) (Fin.cases a as k)) :
    Tracks root cut R (.word c S₀ z₀ z₀' a m S z z' as) := by
  let b := LEx.word c S₀ z₀ z₀' a m S z z' as
  let kid : Fin (m+1) → LEx L := Fin.cases a as
  choose f h1 h2 using hh
  let k (p : Path) : Fin (m+1) := if h : p.headD 0 < m+1 then ⟨_, h⟩ else 0
  have sel (p : Path) (hp : Rot b p) :
      p = (k p).val :: p.tail ∧ atP b p = atP (kid (k p)) p.tail := by
    obtain ⟨V, S, z, z', e, he⟩ := hp
    cases p with
    | nil => simp [b, atP] at he
    | cons i p =>
      cases i with
      | zero => exact ⟨rfl, by simp [b, atP, k, kid]⟩
      | succ i =>
        simp only [b, atP] at he
        split at he
        · rename_i hi
          have heq : k ((i+1) :: p) = (⟨i, hi⟩ : Fin m).succ := by
            apply Fin.ext
            simp [k, hi]
          rw [heq]
          exact ⟨rfl, by simp [b, atP, kid, hi]⟩
        · cases he
  have hr (p : Path) (hp : Rot b p) := (rot_congr (sel p hp).2).mp hp
  refine ⟨fun p => f (k p) p.tail, ?_, ?_⟩
  · intro p hp
    have ht := h1 (k p) p.tail (hr p hp)
    exact ⟨hw _ ht.1, (aligned_congr (sel p hp).2).mpr ht.2⟩
  · intro p hp q hq hpq
    have he : k p = k q := by
      by_contra hne
      exact hd _ _ hne _ (h1 _ _ (hr p hp)).1 _ (h1 _ _ (hr q hq)).1 hpq
    have ht := hr q hq
    change f (k p) p.tail <+: f (k q) q.tail at hpq
    rw [← he] at ht hpq
    have hs := prefix_cons (k p).val (h2 (k p) _ (hr p hp) _ ht hpq)
    have hq' := (sel q hq).1
    rw [← he] at hq'
    rwa [← (sel p hp).1, ← hq'] at hs

private def Fits (root : AT) (cut : Note L → Bool) (R : Region) (e : CEx L) : Prop :=
  ∀ τ ∈ labelingsC (stdPlanC cut) e, Tracks root cut R τ.toL

private def Pack (root : AT) (cut : Note L → Bool) (R : Region) (l : List (CEx L)) : Prop :=
  ∀ {m : ℕ} (es : Fin m → CEx L), List.ofFn es = l →
    ∃ A : Fin m → Region, (∀ i, A i ⊆ R) ∧ (∀ i j, i ≠ j → Apart (A i) (A j)) ∧
      ∀ i, Fits root cut (A i) (es i)

private theorem nil_pack : Pack root cut R [] := by
  intro m es he
  have hm : m = 0 := by simpa using congrArg List.length he
  subst m
  exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

private theorem apart_prepend {m : ℕ} (h : Split R X Y) {A : Fin m → Region}
    (h1 : ∀ i, A i ⊆ Y) (h2 : ∀ i j, i ≠ j → Apart (A i) (A j)) :
    (∀ i, Fin.cases X A i ⊆ R) ∧
    (∀ i j, i ≠ j → Apart (Fin.cases X A i) (Fin.cases X A j)) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => exact h.left
    | succ i => exact (h1 i).trans h.right
  · intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · exact fun x hx y hy => h.lr x hx y (h1 _ hy)
    · exact fun x hx y hy => h.rl x (h1 _ hx) y hy
    · exact h2 _ _ fun he => hij (congrArg Fin.succ he)

private theorem cons_pack {e : CEx L} {es} (h : Split R X Y)
    (he : Fits root cut X e) (hes : Pack root cut Y es) : Pack root cut R (e :: es) := by
  intro m sh hh
  cases m with
  | zero => simp at hh
  | succ m =>
    rw [List.ofFn_succ, List.cons.injEq] at hh
    obtain ⟨A, h1, h2, h3⟩ := hes _ hh.2
    have ha := apart_prepend h h1 h2
    refine ⟨Fin.cases X A, ha.1, ha.2, ?_⟩
    intro k
    cases k using Fin.cases with
    | zero => rw [hh.1]; exact he
    | succ i => exact h3 i

private theorem tracks_branch {m : ℕ} (c : ℝ) (S₀ : Finset (Fin L)) (z₀ z₀' : Config L)
    (a : LEx L) (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L) (bs : Fin m → CLEx L)
    (sh : Fin m → CEx L) (h : Split R X Y) (ha : Tracks root cut X a)
    (hp : Pack root cut Y (List.ofFn sh))
    (hb : ∀ i, bs i ∈ labelingsC (stdPlanC cut) (sh i)) :
    Tracks root cut R (.word c S₀ z₀ z₀' a m S z z' (fun i => (bs i).toL)) := by
  obtain ⟨A, h1, h2, h3⟩ := hp sh rfl
  have hx := apart_prepend h h1 h2
  apply branch _ _ _ _ _ _ _ _ _ (Fin.cases X A) hx.1 hx.2
  intro i
  cases i using Fin.cases with
  | zero => exact ha
  | succ i => exact h3 i _ (hb i)

private theorem shell {σ : SInfo L} {c κ} {e : CEx L} {m : ℕ} {nums : Fin m → NumD L}
    {sh : Fin m → CEx L} (h : Split R X Y) (he : Fits root cut X e)
    (hg : Pack root cut Y (List.ofFn sh)) : Fits root cut R (.shell σ c κ e m nums sh) := by
  intro τ hτ
  obtain ⟨_, a, _, _, as, _, ha, _, has, rfl⟩ := QPBXLabInj.mem_labelingsC_shell hτ
  exact tracks_branch _ _ _ _ _ _ _ _ as sh h
    (unary (he a ha) (Set.Subset.refl _) [] (by rintro ⟨_, _, _, _, _, hx⟩; cases hx)) hg has

mutual
private theorem record : ∀ {y : AT} {e : CEx L} {p : Path},
    TM y e → sub root p = some y → TL root cut cls p e → Fits root cut (Cone p) e
  | _, _, _, .note _ ht _ _, hp, hl => by
    intro τ hτ
    rw [labelingsC] at hτ
    cases hl with
    | noteCut hc _ =>
      rw [ite_eq_left (show (stdPlanC cut).cut _ = true from hc)] at hτ
      obtain rfl := List.mem_singleton.mp hτ
      exact opaque_fit _
    | note hc he _ =>
      rw [ite_eq_right (show (stdPlanC cut).cut _ ≠ true from Bool.eq_false_iff.mp hc)] at hτ
      obtain ⟨_, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
      exact unary (record ht hp he a ha) (Set.Subset.refl _) [] (by rintro ⟨_, _, _, _, _, hx⟩; cases hx)
  | _, _, p, .conj ht, hp, hl => by
    intro τ hτ
    cases hl with | conj he =>
      obtain ⟨_, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
      exact unary (record ht hp he a ha) (Set.Subset.refl _) p
        (fun _ => ⟨List.prefix_refl _, _, _, _, _, a, _, _, rfl, hp, ht, ha⟩)
  | _, _, _, .start, _, _
  | _, _, _, .table, _, _
  | _, _, _, .res, _, _ => by
    intro τ hτ
    obtain rfl := List.mem_singleton.mp hτ
    exact opaque_fit _
  | _, _, p, .pinch ht, hp, hl => by
    intro τ hτ
    cases hl with | pinch _ he =>
      obtain ⟨_, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
      exact unary (record ht (QPBXTCSel.sub_child hp 0) he a ha) (cone_sub p _) []
        (by rintro ⟨_, _, _, _, _, hx⟩; cases hx)
  | _, _, p, .offd ht, hp, hl => by
    intro τ hτ
    cases hl with
    | offd _ he =>
      obtain ⟨_, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
      exact unary (record ht (QPBXTCSel.sub_child hp 0) he a ha) (cone_sub p _) []
        (by rintro ⟨_, _, _, _, _, hx⟩; cases hx)
    | crowd h _ => rw [hp] at h; cases h
  | _, _, _, .crowd _, hp, hl => by
    intro τ hτ
    cases hl with
    | offd h _ => rw [hp] at h; cases h
    | crowd _ hc =>
      obtain ⟨_, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
      rw [labelingsC, ite_eq_left (show (stdPlanC cut).cut _ = true from hc)] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact unary (opaque_fit _) (Set.Subset.refl _) [] (by rintro ⟨_, _, _, _, _, hx⟩; cases hx)
  | _, _, p, .word ht hg, hp, hl => by
    intro τ hτ
    cases hl with | word _ he hs =>
      obtain ⟨_, a, _, _, as, _, ha, _, has, rfl⟩ := QPBXLabInj.mem_labelingsC_word hτ
      exact tracks_branch _ _ _ _ _ _ _ _ as _ (split2 p)
        (record ht (QPBXTCSel.sub_child hp 0) he a ha)
        (colleagues hg (QPBXTCSel.sub_child hp 1) hs) has
private theorem colleagues : ∀ {y : AT} {es : List (CEx L)} {p : Path},
    TMG y es → sub root p = some y → TLG root cut cls p es → Pack root cut (Cone p) es
  | _, _, _, .nil, _, _ => nil_pack
  | _, _, p, .cons hm hc hr, hp, hl => by
    cases hl with | cons _ he hs ht =>
      exact cons_pack (split3 p)
        (shell (splitFork p) (record hm (QPBXTCSel.sub_child hp 0) he)
          (connectors hc (QPBXTCSel.sub_child hp 1) hs))
        (colleagues hr (QPBXTCSel.sub_child hp 2) ht)
private theorem connectors : ∀ {y : AT} {es : List (CEx L)} {p : Path},
    TMC y es → sub root p = some y → TLC root cut cls p es → Pack root cut (Cone p) es
  | _, _, _, .nil, _, _ => nil_pack
  | _, _, p, .cons hm hr, hp, hl => by
    cases hl with | cons _ he ht =>
      exact cons_pack (split2 p) (record hm (QPBXTCSel.sub_child hp 0) he)
        (connectors hr (QPBXTCSel.sub_child hp 1) ht)
end

private theorem start_fit {F : QPRun.RuleFam} {γ : ℝ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    (hm : TM root ((texCAt F γ ω L j).ord i))
    (ht : TL root cut cls [] ((texCAt F γ ω L j).ord i)) :
    Fits root cut Set.univ (texShellAtC F γ ω L j i t) := by
  have hx : Split Set.univ Set.univ (∅ : Region) :=
    ⟨Set.Subset.refl _, Set.empty_subset _, by simp [Apart], by simp [Apart]⟩
  apply shell hx
  · intro τ hτ
    obtain ⟨_, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
    exact unary (record hm rfl ht a ha) (Set.subset_univ _) []
      (by rintro ⟨_, _, _, _, _, he⟩; cases he)
  · intro m es he
    refine ⟨fun _ => ∅, fun _ => Set.Subset.refl _, by simp [Apart], ?_⟩
    intro k τ hτ
    have hk : es k ∈ List.ofFn es := List.mem_ofFn.mpr ⟨k, rfl⟩
    rw [he] at hk
    obtain ⟨_, he'⟩ := List.mem_ofFn.mp hk
    rw [← he'] at hτ
    obtain rfl := List.mem_singleton.mp hτ
    exact opaque_fit _


variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : QXFinal3.Par}
variable {γ : ℝ} {ω : Disorder} {j : ℕ}
local notation "F" => QXFinal3.F3g Crec P q

/-- Incomparable rotation positions map to incomparable tree positions. The
labels below each rotation are valid labels of the matched tree operand. -/
theorem tree_map (hγ : (F).InRange γ) {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t) {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC (cutYO F γ (2/3) L ω j i t)) (texShellAtC F γ ω L j i t))
    (B : Finset (List ℕ)) (hrot : ∀ p ∈ B, ∃ V S z z' b,
      atP τ.toL p = some (.un (.conj V) S z z' b))
    (hanti : ∀ p ∈ B, ∀ r ∈ B, p <+: r → p = r) :
    ∃ tp : List ℕ → List ℕ,
      (∀ p ∈ B, ∀ r ∈ B, p ≠ r → ¬ tp p <+: tp r) ∧
      ∀ p ∈ B, Aligned (QPBXY.rootT F γ L ω j i) (cutYO F γ (2/3) L ω j i t) τ.toL p (tp p) := by
  have hl := QXFinal.legal_X P.densityBound hγ
  have htm := (linv_canon hl hf.1 L j).1.ord i
  have ht := QPBXTCCresFin.treeLink_F3Og hγ L ω j i t hf
  obtain ⟨f, h1, h2⟩ := start_fit (root := QPBXY.rootT F γ L ω j i) htm ht τ hτ
  refine ⟨f, ?_, fun p hp => (h1 p (hrot p hp)).2⟩
  intro p hp r hr hne hpr
  rcases h2 p (hrot p hp) r (hrot r hr) hpr with h | h
  · exact hne (hanti p hp r hr h)
  · exact hne (hanti r hr p hp h).symm

end Coordinates
end QAEncoder
