import imbrie.QREBAnc
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXEncF
import imbrie.QPCodexCellRule
import imbrie.QPCodexShellAddress

/-! # QREBAncA · W2-A: locality of both rule-3 encoders (`FlLocalStmt`)

Frozen statement: `QREBAnc.FlLocalStmt`. New file only. The third conjunct uses the frozen
`SpineReorderStmt` (W2-B) as a hypothesis: `flLocal_of_reorder`. -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL QPT2Cat QPT2Code QPBXT
open QPBXEncF QPCodex.CellRule QPCodex.ShellAddress

namespace QREBAnc

variable {L : ℕ}

/-! ## 1. Locality of a single pass at a fixed cursor -/

/-- A pass is local for `R` (single cursor). -/
def LP (f : (ℤ → Bool) → QPCodex.ShellAddress.Pass) (R : Finset ℤ) : Prop :=
  (∀ r r', (∀ x ∈ R, r x = r' x) →
    (f r).1 = (f r').1 ∧ (f r).2.1 = (f r').2.1 ∧ ∀ x ∈ R, (f r).2.2 x = (f r').2.2 x) ∧
  ∀ r x, x ∉ R → (f r).2.2 x = r x

theorem LP_mono {f : (ℤ → Bool) → QPCodex.ShellAddress.Pass} {R R' : Finset ℤ} (hf : LP f R)
    (hR : R ⊆ R') : LP f R' := by
  refine ⟨fun r r' h => ?_, fun r x hx => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hf.1 r r' (fun x hx => h x (hR hx))
    refine ⟨h1, h2, fun x hx => ?_⟩
    by_cases hxR : x ∈ R
    · exact h3 x hxR
    · rw [hf.2 r x hxR, hf.2 r' x hxR]; exact h x hx
  · exact hf.2 r x (fun h => hx (hR h))

theorem flipSet_apply (r : ℤ → Bool) (ch : Finset ℤ) (x : ℤ) :
    flipSet r ch x = xor (r x) (decide (x ∈ ch)) := rfl

theorem chargeOf_congr {r r' : ℤ → Bool} {W : Finset ℤ} (h : ∀ x ∈ W, r x = r' x) (T : Finset ℤ) :
    chargeOf r W T = chargeOf r' W T := by
  unfold chargeOf
  exact Finset.filter_congr (fun x hx => by rw [h x hx])

theorem LP_map (f : (ℤ → Bool) → QPCodex.ShellAddress.Pass) (R : Finset ℤ)
    (F G : List Flow → List Flow) (hf : LP f R) :
    LP (fun r => (F (f r).1, G (f r).2.1, (f r).2.2)) R := by
  refine ⟨fun r r' h => ?_, fun r x hx => hf.2 r x hx⟩
  obtain ⟨h1, h2, h3⟩ := hf.1 r r' h
  exact ⟨by simp only [h1], by simp only [h2], h3⟩

theorem LP_wrap (f : (ℤ → Bool) → QPCodex.ShellAddress.Pass) (R a b : Finset ℤ)
    (F G : List Flow → List Flow) (hf : LP f R) (ha : a ⊆ R) (hb : b ⊆ R) :
    LP (fun r => (F (f (flipSet r a)).1, G (f (flipSet r a)).2.1,
      flipSet (f (flipSet r a)).2.2 b)) R := by
  refine ⟨fun r r' h => ?_, fun r x hx => ?_⟩
  · have hag : ∀ x ∈ R, flipSet r a x = flipSet r' a x := by
      intro x hx; rw [flipSet_apply, flipSet_apply, h x hx]
    obtain ⟨h1, h2, h3⟩ := hf.1 _ _ hag
    refine ⟨by simp only [h1], by simp only [h2], fun x hx => ?_⟩
    dsimp only
    rw [flipSet_apply, flipSet_apply, h3 x hx]
  · have hxa : x ∉ a := fun h => hx (ha h)
    have hxb : x ∉ b := fun h => hx (hb h)
    dsimp only
    rw [flipSet_apply, hf.2 _ x hx, flipSet_apply]
    simp [hxa, hxb]

theorem LP_slot (o : Bool) (c : ℤ) (W T T' R : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → QPCodex.ShellAddress.Pass) (rows : ℤ → List (ℕ × ℤ × ℕ))
    (hin : LP (inner (if h : W.Nonempty then W.min' h else c)) R) (hW : W ⊆ R) :
    LP (fun r => slotF o c r W T T' inner rows) R := by
  generalize hc' : (if h : W.Nonempty then W.min' h else c) = c' at hin
  refine ⟨fun r r' h => ?_, fun r x hx => ?_⟩
  · have hc1 : chargeOf r W (if o then T' else T) = chargeOf r' W (if o then T' else T) :=
      chargeOf_congr (fun x hx => h x (hW hx)) _
    have hag : ∀ x ∈ R, flipSet r (chargeOf r W (if o then T' else T)) x =
        flipSet r' (chargeOf r' W (if o then T' else T)) x := by
      intro x hx; rw [flipSet_apply, flipSet_apply, hc1, h x hx]
    obtain ⟨h1, h2, h3⟩ := hin.1 _ _ hag
    have hc2 : chargeOf (inner c' (flipSet r (chargeOf r W (if o then T' else T)))).2.2 W
          (if o then T else T') =
        chargeOf (inner c' (flipSet r' (chargeOf r' W (if o then T' else T)))).2.2 W
          (if o then T else T') := chargeOf_congr (fun x hx => h3 x (hW hx)) _
    simp only [slotF, hc']
    generalize chargeOf r W (if o then T' else T) = q at *
    generalize chargeOf r' W (if o then T' else T) = q' at *
    subst hc1
    refine ⟨?_, ?_, fun x hx => ?_⟩
    · simp only [h1, hc2]
    · simp only [h2, hc2]
    · rw [flipSet_apply, flipSet_apply, h3 x hx, hc2]
  · have hxW : x ∉ W := fun h => hx (hW h)
    simp only [slotF, hc']
    rw [flipSet_apply, hin.2 _ x hx, flipSet_apply]
    have h1 : x ∉ chargeOf r W (if o then T' else T) := fun h => hxW (Finset.mem_filter.1 h).1
    have h2 : x ∉ chargeOf (inner c' (flipSet r (chargeOf r W (if o then T' else T)))).2.2 W
        (if o then T else T') := fun h => hxW (Finset.mem_filter.1 h).1
    simp [h1, h2]

theorem LP_coll (o : Bool) (j : Finset ℤ) (c : ℤ) (W T T' R : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → QPCodex.ShellAddress.Pass)
    (hs : LP (fun r => slotF o c r W T T' inner fun _ => []) R) (hj : j ⊆ R) :
    LP (fun r => collF o j c r W T T' inner) R :=
  LP_wrap _ R j j (fun l => [portOf c j] ++ l ++ [portOf c j])
    (fun l => [portOf c j] ++ l ++ [portOf c j]) hs hj hj

theorem LP_un (k : UKind L) (N : Finset (Fin L)) (U R0 chI chO : Finset ℤ) (c : ℤ)
    (slot : (ℤ → Bool) → QPCodex.ShellAddress.Pass) (R : Finset ℤ) (hs : LP slot R)
    (hk : ∀ T, k = .conj T → mask T N U R0 ⊆ R) :
    LP (fun r => unF3 k N U R0 chI chO c r slot) R := by
  cases k with
  | conj T =>
      exact LP_wrap slot R (chI ∩ mask T N U R0) (chO ∩ mask T N U R0)
        (fun l => portsG c (ndS T) (chI ∩ mask T N U R0) ++ l ++
          portsG c (ndS T) (chO ∩ mask T N U R0))
        (fun l => portsG c (ndS T) (chI ∩ mask T N U R0) ++ l ++
          portsG c (ndS T) (chO ∩ mask T N U R0)) hs
        (Finset.inter_subset_right.trans (hk T rfl)) (Finset.inter_subset_right.trans (hk T rfl))
  | _ => exact hs

/-! ## 2. Spines -/

theorem LP_spine {m : ℕ} (fac : Fin m → ℤ → (ℤ → Bool) → QPCodex.ShellAddress.Pass)
    (R : Fin m → Finset ℤ) (Rt : Finset ℤ) (hR : ∀ j, R j ⊆ Rt)
    (hf : ∀ j c, LP (fac j c) (R j)) (a : Fin m → ℤ) :
    ∀ (l : List (Fin m)) (p : ℤ), LP (fun r => QPBXLab.spineO fac a l p r) Rt
  | [], p => ⟨fun r r' h => ⟨rfl, rfl, fun x hx => by simpa [QPBXLab.spineO] using h x hx⟩,
      fun r x _ => rfl⟩
  | k :: ks, p => by
      have ih := LP_spine fac R Rt hR hf a ks (a k)
      refine ⟨fun r r' h => ?_, fun r x hx => ?_⟩
      · obtain ⟨h1, h2, h3⟩ := (hf k (a k)).1 r r' (fun x hx => h x (hR k hx))
        have hag : ∀ x ∈ Rt, (fac k (a k) r).2.2 x = (fac k (a k) r').2.2 x := by
          intro x hx
          by_cases hxk : x ∈ R k
          · exact h3 x hxk
          · rw [(hf k (a k)).2 r x hxk, (hf k (a k)).2 r' x hxk]; exact h x hx
        obtain ⟨g1, g2, g3⟩ := ih.1 _ _ hag
        refine ⟨?_, ?_, fun x hx => ?_⟩
        · simp only [QPBXLab.spineO, h1, g1]
        · simp only [QPBXLab.spineO, h2, g2]
        · simp only [QPBXLab.spineO]; exact g3 x hx
      · simp only [QPBXLab.spineO]
        rw [ih.2 _ x hx]
        exact (hf k (a k)).2 r x (fun h => hx (hR k h))

/-! ## 3. The factor family of a word, generic in the recursive encoder -/

/-- The factor family of a word (as in `flF3`/`flF3C`), for a recursive encoder `fl`. -/
def facWG (fl : LEx L → List ℕ → ℤ → (ℤ → Bool) → QPCodex.ShellAddress.Pass) (cells : Cells L)
    (plusAt : ℕ → Config L) (U : Finset ℤ) (g : Gd) (pos : List ℕ) (S0 : Finset (Fin L))
    (z0 z0' : Config L) (a0 : LEx L) {m : ℕ} (S : Fin m → Finset (Fin L))
    (z z' : Fin m → Config L) (as : Fin m → LEx L) :
    Fin (m + 1) → ℤ → (ℤ → Bool) → QPCodex.ShellAddress.Pass := fun j =>
  Fin.cases
    (fun c' r' => slotF (g.ori (pos ++ [0])) c' r' (img S0) (tgt S0 z0 (plusAt 0))
      (tgt S0 z0' (plusAt 0)) (fun c'' r'' => fl a0 (pos ++ [0]) c'' r'')
      fun _ => [])
    (fun k c' r' => collF (g.ori (pos ++ [k.val + 1]))
      ((g.chI (pos ++ [k.val + 1]) \ dropped (cells (pos ++ [k.val + 1])) U (as k)) ∩
        (img (S k) ∪ usubF (as k))) c' r'
      (img (S k)) (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
      (fun c'' r'' => fl (as k) (pos ++ [k.val + 1]) c'' r''))
    j

theorem facWG_LP (fl : LEx L → List ℕ → ℤ → (ℤ → Bool) → QPCodex.ShellAddress.Pass)
    (cells : Cells L) (plusAt : ℕ → Config L) (U : Finset ℤ) (g : Gd) (pos : List ℕ)
    (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : LEx L) {m : ℕ} (S : Fin m → Finset (Fin L))
    (z z' : Fin m → Config L) (as : Fin m → LEx L)
    (h0 : ∀ c, LP (fl a0 (pos ++ [0]) c) (reachC cells U a0 (pos ++ [0])))
    (hk : ∀ (k : Fin m) c, LP (fl (as k) (pos ++ [k.val + 1]) c)
      (reachC cells U (as k) (pos ++ [k.val + 1]))) :
    ∀ j c, LP (facWG fl cells plusAt U g pos S0 z0 z0' a0 S z z' as j c)
      (rchWC cells U pos S0 a0 S as j) := by
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · intro c
    simp only [facWG, rchWC, Fin.cases_zero]
    refine LP_slot _ _ _ _ _ _ _ _ ?_ Finset.subset_union_left
    exact LP_mono (h0 _) Finset.subset_union_right
  · intro c
    simp only [facWG, rchWC, Fin.cases_succ]
    refine LP_coll _ _ _ _ _ _ _ _ ?_ ?_
    · refine LP_slot _ _ _ _ _ _ _ _ ?_ Finset.subset_union_left
      exact LP_mono (hk k _) Finset.subset_union_right
    · exact Finset.inter_subset_right.trans
        (Finset.union_subset_union le_rfl (usubF_sub_reachC cells U (as k) _))


theorem LP_flip (P Q : List Flow) (ch R : Finset ℤ) (hch : ch ⊆ R) :
    LP (fun r => (P, Q, flipSet r ch)) R := by
  refine ⟨fun r r' h => ⟨rfl, rfl, fun x hx => ?_⟩, fun r x hx => ?_⟩
  · dsimp only; rw [flipSet_apply, flipSet_apply, h x hx]
  · have : x ∉ ch := fun h => hx (hch h)
    dsimp only; rw [flipSet_apply]; simp [this]

theorem rchWC_sub_reachC (cells : Cells L) (U : Finset ℤ) (pos : List ℕ) (c0 : ℝ)
    (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : LEx L) {m : ℕ} (S : Fin m → Finset (Fin L))
    (z z' : Fin m → Config L) (as : Fin m → LEx L) (j : Fin (m + 1)) :
    rchWC cells U pos S0 a0 S as j ⊆ reachC cells U (.word c0 S0 z0 z0' a0 m S z z' as) pos := by
  refine Fin.cases ?_ (fun k => ?_) j
  · simp only [rchWC, reachC, Fin.cases_zero]
    exact Finset.subset_union_left
  · simp only [rchWC, reachC, Fin.cases_succ]
    intro x hx
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hx⟩)

/-! ## 4. Label effects agree -/

theorem slotF_lab (o : Bool) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner inner' : ℤ → (ℤ → Bool) → QPCodex.ShellAddress.Pass) (rows : ℤ → List (ℕ × ℤ × ℕ))
    (h : ∀ c' r', (inner c' r').2.2 = (inner' c' r').2.2) :
    (slotF o c r W T T' inner rows).2.2 = (slotF o c r W T T' inner' rows).2.2 := by
  simp only [slotF, h]

theorem collF_lab (o : Bool) (j : Finset ℤ) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner inner' : ℤ → (ℤ → Bool) → QPCodex.ShellAddress.Pass)
    (h : ∀ c' r', (inner c' r').2.2 = (inner' c' r').2.2) :
    (collF o j c r W T T' inner).2.2 = (collF o j c r W T T' inner').2.2 := by
  simp only [collF, slotF, h]

theorem unF3_lab (k : UKind L) (N : Finset (Fin L)) (U R0 chI chO : Finset ℤ) (c : ℤ)
    (r : ℤ → Bool) (slot slot' : (ℤ → Bool) → QPCodex.ShellAddress.Pass)
    (h : ∀ r, (slot r).2.2 = (slot' r).2.2) :
    (unF3 k N U R0 chI chO c r slot).2.2 = (unF3 k N U R0 chI chO c r slot').2.2 := by
  cases k with
  | conj T => simp only [unF3, h]
  | _ => exact h r

theorem facWG_lab (fl fl' : LEx L → List ℕ → ℤ → (ℤ → Bool) → QPCodex.ShellAddress.Pass)
    (cells : Cells L) (plusAt : ℕ → Config L) (U : Finset ℤ) (g : Gd) (pos : List ℕ)
    (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : LEx L) {m : ℕ} (S : Fin m → Finset (Fin L))
    (z z' : Fin m → Config L) (as : Fin m → LEx L)
    (h0 : ∀ c r, (fl a0 (pos ++ [0]) c r).2.2 = (fl' a0 (pos ++ [0]) c r).2.2)
    (hk : ∀ (k : Fin m) c r, (fl (as k) (pos ++ [k.val + 1]) c r).2.2 =
      (fl' (as k) (pos ++ [k.val + 1]) c r).2.2) :
    ∀ j c r, (facWG fl cells plusAt U g pos S0 z0 z0' a0 S z z' as j c r).2.2 =
      (facWG fl' cells plusAt U g pos S0 z0 z0' a0 S z z' as j c r).2.2 := by
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · intro c r
    simp only [facWG, Fin.cases_zero]
    exact slotF_lab _ _ _ _ _ _ _ _ _ (fun c' r' => h0 c' r')
  · intro c r
    simp only [facWG, Fin.cases_succ]
    exact collF_lab _ _ _ _ _ _ _ _ _ (fun c' r' => hk k c' r')


theorem facLocal_of_LP {m : ℕ} (fac : Fin m → ℤ → (ℤ → Bool) → QPCodex.ShellAddress.Pass)
    (R : Fin m → Finset ℤ) (h : ∀ j c, LP (fac j c) (R j)) : FacLocal fac R := by
  refine ⟨fun j c r r' hr => ?_, fun j c r x hx => (h j c).2 r x hx⟩
  obtain ⟨h1, h2, h3⟩ := (h j c).1 r r' hr
  refine ⟨h1, h2, fun x => ?_⟩
  by_cases hx : x ∈ R j
  · rw [h3 x hx, hr x hx]
  · rw [(h j c).2 r x hx, (h j c).2 r' x hx]; simp

/-! ## 5. The induction -/

theorem flLocal_aux (hB : SpineReorderStmt) (cells : Cells L) (plusAt : ℕ → Config L)
    (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (U : Finset ℤ) (g : Gd) :
    ∀ (a : LEx L) (pos : List ℕ),
      (∀ c, LP (flF3C cells plusAt val keep U g a pos c) (reachC cells U a pos)) ∧
      (∀ c, LP (flF3 cells plusAt val keep U g a pos c) (reachC cells U a pos)) ∧
      ∀ c r, (flF3C cells plusAt val keep U g a pos c r).2.2 =
        (flF3 cells plusAt val keep U g a pos c r).2.2
  | .opq e, pos => by
      have hE : ∀ c, flF3C cells plusAt val keep U g (.opq e) pos c =
          flF3 cells plusAt val keep U g (.opq e) pos c := fun c => rfl
      have hL : ∀ c, LP (flF3C cells plusAt val keep U g (.opq e) pos c)
          (reachC cells U (.opq e) pos) := by
        intro c
        have : flF3C cells plusAt val keep U g (.opq e) pos c = fun r =>
            ([portOf c (g.chI pos ∩ (U ∩ ndS (TEx.teval e)))],
             [portOf c (g.chI pos ∩ (U ∩ ndS (TEx.teval e)))],
             flipSet r (g.chI pos ∩ (U ∩ ndS (TEx.teval e)))) := funext fun r => rfl
        rw [this]
        exact LP_flip _ _ _ _ (by simp only [reachC]; exact Finset.inter_subset_right)
      exact ⟨hL, fun c => by rw [← hE]; exact hL c, fun c r => by rw [hE]⟩
  | .un k S z z' a, pos => by
      obtain ⟨ih1, ih2, ih3⟩ := flLocal_aux hB cells plusAt val keep U g a (pos ++ [0])
      have hk : ∀ T, k = .conj T → mask T (cells pos) U (img S ∪ reachF U a) ⊆
          reachC cells U (.un k S z z' a) pos := by
        intro T hT; subst hT; simp only [reachC]; exact Finset.subset_union_right
      have hS : img S ⊆ reachC cells U (.un k S z z' a) pos := by
        simp only [reachC]; exact Finset.subset_union_left.trans Finset.subset_union_left
      have hA : reachC cells U a (pos ++ [0]) ⊆ reachC cells U (.un k S z z' a) pos := by
        simp only [reachC]; exact Finset.subset_union_right.trans Finset.subset_union_left
      refine ⟨fun c => ?_, fun c => ?_, fun c r => ?_⟩
      · have : flF3C cells plusAt val keep U g (.un k S z z' a) pos c = fun r =>
            unF3 k (cells pos) U (img S ∪ reachF U a) (g.chI pos) (g.chO pos) c r fun r0 =>
              slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt k)) (tgt S z' (slotPlus plusAt k))
                (fun c' r' => flF3C cells plusAt val keep U g a (pos ++ [0]) c' r')
                (nodeRows plusAt val keep k z z') := funext fun r => rfl
        rw [this]
        exact LP_un _ _ _ _ _ _ _ _ _ (LP_slot _ _ _ _ _ _ _ _ (LP_mono (ih1 _) hA) hS) hk
      · have : flF3 cells plusAt val keep U g (.un k S z z' a) pos c = fun r =>
            unF3 k (cells pos) U (img S ∪ reachF U a) (g.chI pos) (g.chO pos) c r fun r0 =>
              slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt k)) (tgt S z' (slotPlus plusAt k))
                (fun c' r' => flF3 cells plusAt val keep U g a (pos ++ [0]) c' r')
                (nodeRows plusAt val keep k z z') := funext fun r => rfl
        rw [this]
        exact LP_un _ _ _ _ _ _ _ _ _ (LP_slot _ _ _ _ _ _ _ _ (LP_mono (ih2 _) hA) hS) hk
      · show (unF3 k (cells pos) U (img S ∪ reachF U a) (g.chI pos) (g.chO pos) c r fun r0 =>
              slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt k)) (tgt S z' (slotPlus plusAt k))
                (fun c' r' => flF3C cells plusAt val keep U g a (pos ++ [0]) c' r')
                (nodeRows plusAt val keep k z z')).2.2 =
            (unF3 k (cells pos) U (img S ∪ reachF U a) (g.chI pos) (g.chO pos) c r fun r0 =>
              slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt k)) (tgt S z' (slotPlus plusAt k))
                (fun c' r' => flF3 cells plusAt val keep U g a (pos ++ [0]) c' r')
                (nodeRows plusAt val keep k z z')).2.2
        exact unF3_lab _ _ _ _ _ _ _ _ _ _ (fun r0 => slotF_lab _ _ _ _ _ _ _ _ _
          (fun c' r' => ih3 c' r'))
  | .word c0 S0 z0 z0' a0 m S z z' as, pos => by
      have ih0 := flLocal_aux hB cells plusAt val keep U g a0 (pos ++ [0])
      have ihk := fun k : Fin m => flLocal_aux hB cells plusAt val keep U g (as k) (pos ++ [k.val + 1])
      have hFC := facWG_LP (flF3C cells plusAt val keep U g) cells plusAt U g pos S0 z0 z0' a0 S z z'
        as ih0.1 (fun k => (ihk k).1)
      have hFO := facWG_LP (flF3 cells plusAt val keep U g) cells plusAt U g pos S0 z0 z0' a0 S z z'
        as ih0.2.1 (fun k => (ihk k).2.1)
      have hlab := facWG_lab (flF3C cells plusAt val keep U g) (flF3 cells plusAt val keep U g)
        cells plusAt U g pos S0 z0 z0' a0 S z z' as ih0.2.2 (fun k => (ihk k).2.2)
      have hsub := rchWC_sub_reachC cells U pos c0 S0 z0 z0' a0 S z z' as
      have keyC : ∀ c, flF3C cells plusAt val keep U g (.word c0 S0 z0 z0' a0 m S z z' as) pos c =
          fun r => (hdrF g pos m ++ (QPBXLab.spineO
              (facWG (flF3C cells plusAt val keep U g) cells plusAt U g pos S0 z0 z0' a0 S z z' as)
              (QPBXEncFInj.ancW c S0 a0 S as)
              (topoF (QPBXEncFInj.edgeW (fun i => g.side (pos ++ [i]))
                (rchWC cells U pos S0 a0 S as)) (QPBXEncFInj.ancW c S0 a0 S as)) c r).1,
            hdrF g pos m ++ (QPBXLab.spineO
              (facWG (flF3C cells plusAt val keep U g) cells plusAt U g pos S0 z0 z0' a0 S z z' as)
              (QPBXEncFInj.ancW c S0 a0 S as)
              (topoF (QPBXEncFInj.edgeW (fun i => g.side (pos ++ [i]))
                (rchWC cells U pos S0 a0 S as)) (QPBXEncFInj.ancW c S0 a0 S as)) c r).2.1,
            (QPBXLab.spineO
              (facWG (flF3C cells plusAt val keep U g) cells plusAt U g pos S0 z0 z0' a0 S z z' as)
              (QPBXEncFInj.ancW c S0 a0 S as)
              (topoF (QPBXEncFInj.edgeW (fun i => g.side (pos ++ [i]))
                (rchWC cells U pos S0 a0 S as)) (QPBXEncFInj.ancW c S0 a0 S as)) c r).2.2) :=
        fun c => funext fun r => rfl
      have keyO : ∀ c, flF3 cells plusAt val keep U g (.word c0 S0 z0 z0' a0 m S z z' as) pos c =
          fun r => (hdrF g pos m ++ (QPBXLab.spineO
              (facWG (flF3 cells plusAt val keep U g) cells plusAt U g pos S0 z0 z0' a0 S z z' as)
              (QPBXEncFInj.ancW c S0 a0 S as)
              (topoF (QPBXEncFInj.edgeW (fun i => g.side (pos ++ [i]))
                (QPBXEncFInj.rchW U S0 a0 S as)) (QPBXEncFInj.ancW c S0 a0 S as)) c r).1,
            hdrF g pos m ++ (QPBXLab.spineO
              (facWG (flF3 cells plusAt val keep U g) cells plusAt U g pos S0 z0 z0' a0 S z z' as)
              (QPBXEncFInj.ancW c S0 a0 S as)
              (topoF (QPBXEncFInj.edgeW (fun i => g.side (pos ++ [i]))
                (QPBXEncFInj.rchW U S0 a0 S as)) (QPBXEncFInj.ancW c S0 a0 S as)) c r).2.1,
            (QPBXLab.spineO
              (facWG (flF3 cells plusAt val keep U g) cells plusAt U g pos S0 z0 z0' a0 S z z' as)
              (QPBXEncFInj.ancW c S0 a0 S as)
              (topoF (QPBXEncFInj.edgeW (fun i => g.side (pos ++ [i]))
                (QPBXEncFInj.rchW U S0 a0 S as)) (QPBXEncFInj.ancW c S0 a0 S as)) c r).2.2) :=
        fun c => funext fun r => rfl
      refine ⟨fun c => ?_, fun c => ?_, fun c r => ?_⟩
      · rw [keyC]
        exact LP_map _ _ _ _ (LP_spine _ _ _ hsub hFC _ _ _)
      · rw [keyO]
        exact LP_map _ _ _ _ (LP_spine _ _ _ hsub hFO _ _ _)
      · rw [keyC, keyO]
        obtain ⟨ρ, -, -, h3⟩ := hB (m + 1)
          (facWG (flF3C cells plusAt val keep U g) cells plusAt U g pos S0 z0 z0' a0 S z z' as)
          (facWG (flF3 cells plusAt val keep U g) cells plusAt U g pos S0 z0 z0' a0 S z z' as)
          (rchWC cells U pos S0 a0 S as) (QPBXEncFInj.ancW c S0 a0 S as)
          (topoF (QPBXEncFInj.edgeW (fun i => g.side (pos ++ [i])) (rchWC cells U pos S0 a0 S as))
            (QPBXEncFInj.ancW c S0 a0 S as))
          (topoF (QPBXEncFInj.edgeW (fun i => g.side (pos ++ [i])) (QPBXEncFInj.rchW U S0 a0 S as))
            (QPBXEncFInj.ancW c S0 a0 S as)) r
          (facLocal_of_LP _ _ hFC) (facLocal_of_LP _ _ (fun j c => LP_mono (hFO j c) (le_refl _)))
          hlab
          ((QPBXEncFBits.topoF_perm _ _).nodup_iff.2 (List.nodup_finRange _))
          ((QPBXEncFBits.topoF_perm _ _).trans (QPBXEncFBits.topoF_perm _ _).symm)
          (fun x _ y _ hne hc => orders_agree _ _ _ (rchWC_sub_rchW cells U pos S0 a0 S as) _ x y hne hc)
        exact h3 c c


/-- **W2-A, given the reordering lemma W2-B** (`QREBAnc.spineReorder`). -/
theorem flLocal_of_reorder (hB : SpineReorderStmt) : FlLocalStmt := by
  intro L cells plusAt val keep U g a pos
  obtain ⟨h1, h2, h3⟩ := flLocal_aux hB cells plusAt val keep U g a pos
  exact ⟨facLocal_of_LP _ _ (fun _ c => h1 c), facLocal_of_LP _ _ (fun _ c => h2 c), h3⟩

end QREBAnc
