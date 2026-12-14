import imbrie.QFClsTrS
import imbrie.QPBXCarry
import imbrie.QFClsPin

/-! # QFClsKx · proof of `KillExtStmt` (far-end commutator step)

QA workflow, lead `cls`, round 2, worker `cls-r2-kx`. New file.

Plan: `dph K X = 0` iff every entry of `X` between `K`-agreeing configurations vanishes. For `u = v` on `K`, both
`(A B) u v` and `(B A) u v` are single sums with the forced middle configuration, and the two single terms agree
by the entry lemma (an operator supported on `W` has entries unchanged when row and column are overwritten by the
same values on a set where they agree, off `W`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL QFClsPin

namespace QFClsKx

variable {L : ℕ}

/-- overwrite `s` by `r` on `T` -/
def ow (T : Finset (Fin L)) (r s : Config L) : Config L := fun x => if x ∈ T then r x else s x

/-- single-site entry lemma -/
theorem entry_upd {W : Finset (Fin L)} {X : Op L} (hX : MFI.SupportedOn W X) (j : Fin L) (hj : j ∉ W)
    (s t : Config L) (h : s j = t j) (b : Fin 2) :
    X (Function.update s j b) (Function.update t j b) = X s t := by
  -- relation from commuting with the matrix unit e_{b, a}, a = t j
  obtain ⟨a, ha⟩ : ∃ a, a = t j := ⟨_, rfl⟩
  have hc := hX j hj (Matrix.single b a (1 : ℂ))
  have := congrArg (fun M : Op L => M (Function.update s j b) t) hc.eq
  simp only [MFI.siteOp_mul_apply, MFI.mul_siteOp_apply] at this
  have h1 : ∀ c : Fin 2, (Matrix.single b a (1 : ℂ)) ((Function.update s j b) j) c *
      X (Function.update (Function.update s j b) j c) t = if c = a then X (Function.update s j a) t else 0 := by
    intro c
    by_cases hc : c = a
    · subst hc; simp
    · simp [hc, Ne.symm hc]
  have h2 : ∀ c : Fin 2, X (Function.update s j b) (Function.update t j c) *
      (Matrix.single b a (1 : ℂ)) c (t j) = if c = b then X (Function.update s j b) (Function.update t j b) else 0 := by
    intro c
    by_cases hc : c = b
    · subst hc; simp [← ha]
    · simp [hc, Ne.symm hc]
  simp only [h1, h2] at this
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
  have e1 : Function.update s j a = s := by rw [ha, ← h]; exact Function.update_eq_self j s
  rw [e1] at this
  exact this.symm

theorem entry_ow {W : Finset (Fin L)} {X : Op L} (hX : MFI.SupportedOn W X) :
    ∀ (T : Finset (Fin L)), (∀ x ∈ T, x ∉ W) → ∀ (r s t : Config L), (∀ x ∈ T, s x = t x) →
      X (ow T r s) (ow T r t) = X s t := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ r s t _
    have e : ∀ q : Config L, ow (∅ : Finset (Fin L)) r q = q := fun q => by funext x; simp [ow]
    rw [e, e]
  | @insert j T hjT ih =>
    intro hT r s t hst
    have hjW : j ∉ W := hT j (Finset.mem_insert_self _ _)
    have hT' : ∀ x ∈ T, x ∉ W := fun x hx => hT x (Finset.mem_insert_of_mem hx)
    have hs : ow (insert j T) r s = ow T r (Function.update s j (r j)) := by
      funext x
      by_cases hx : x = j
      · subst hx; simp [ow, hjT]
      · by_cases hxT : x ∈ T <;> simp [ow, hx, hxT]
    have ht : ow (insert j T) r t = ow T r (Function.update t j (r j)) := by
      funext x
      by_cases hx : x = j
      · subst hx; simp [ow, hjT]
      · by_cases hxT : x ∈ T <;> simp [ow, hx, hxT]
    rw [hs, ht, ih hT' r _ _]
    · exact entry_upd hX j hjW s t (hst j (Finset.mem_insert_self _ _)) _
    · intro x hx
      have hxj : x ≠ j := fun h => hjT (h ▸ hx)
      simp [Function.update_of_ne hxj, hst x (Finset.mem_insert_of_mem hx)]

theorem killExt : QFClsTrS.KillExtStmt := by
  intro L K WA WB A B hBlk hA hB hdis
  rw [dph_eq_zero_iff]
  intro u v huv
  have hBlk' := (blkD_iff_entries K A).mp hBlk
  have hAe : ∀ a b : Config L, A a b ≠ 0 → (∀ x ∈ K, a x = b x) := by
    intro a b hne; by_contra hc; exact hne (hBlk' a b hc)
  have hAf : ∀ a b : Config L, A a b ≠ 0 → ∀ x, x ∉ WA → a x = b x := by
    intro a b hne x hx
    by_cases hxK : x ∈ K
    · exact hAe a b hne x hxK
    · by_contra hc
      exact hne (QPBXCarry.entry_eq_zero hA x (by simp [hx, hxK]) a b hc)
  have hBs : ∀ a b : Config L, B a b ≠ 0 → ∀ x, x ∉ WB → x ∉ K → a x = b x := by
    intro a b hne x hx hxK
    by_contra hc
    exact hne (QPBXCarry.entry_eq_zero hB x (by simp [hx, hxK]) a b hc)
  unfold PX.comm
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  by_cases hcase : ∀ x, x ∉ WA → x ∉ WB → u x = v x
  · -- the forced middle configurations
    let ws : Config L := ow WA v u
    let wp : Config L := ow WB v u
    have e1 : ∑ w, A u w * B w v = A u ws * B ws v := by
      apply Finset.sum_eq_single ws
      · intro w _ hw
        by_cases h1 : A u w = 0
        · simp [h1]
        by_cases h2 : B w v = 0
        · simp [h2]
        exfalso; apply hw
        funext x
        simp only [ws, ow]
        by_cases hxA : x ∈ WA
        · simp only [hxA, ↓reduceIte]
          by_cases hxK : x ∈ K
          · rw [← huv x hxK, ← hAe u w h1 x hxK]
          · have : x ∉ WB := fun h => Finset.disjoint_left.mp hdis hxA h
            exact hBs w v h2 x this hxK
        · simp only [hxA, ↓reduceIte]
          exact (hAf u w h1 x hxA).symm
      · intro h; exact absurd (Finset.mem_univ _) h
    have e2 : ∑ w, B u w * A w v = B u wp * A wp v := by
      apply Finset.sum_eq_single wp
      · intro w _ hw
        by_cases h1 : B u w = 0
        · simp [h1]
        by_cases h2 : A w v = 0
        · simp [h2]
        exfalso; apply hw
        funext x
        simp only [wp, ow]
        by_cases hxB : x ∈ WB
        · simp only [hxB, ↓reduceIte]
          by_cases hxK : x ∈ K
          · exact hAe w v h2 x hxK
          · have : x ∉ WA := fun h => Finset.disjoint_left.mp hdis h hxB
            exact hAf w v h2 x this
        · simp only [hxB, ↓reduceIte]
          by_cases hxK : x ∈ K
          · rw [huv x hxK]; exact (hAe w v h2 x hxK)
          · exact (hBs u w h1 x hxB hxK).symm
      · intro h; exact absurd (Finset.mem_univ _) h
    have f1 : A u ws = A wp v := by
      have := entry_ow hA (WB \ K) (by
        intro x hx hx'
        simp only [Finset.mem_sdiff] at hx
        rcases Finset.mem_union.mp hx' with h | h
        · exact Finset.disjoint_left.mp hdis h hx.1
        · exact hx.2 h) v u ws (by
        intro x hx
        simp only [Finset.mem_sdiff] at hx
        have : x ∉ WA := fun h => Finset.disjoint_left.mp hdis h hx.1
        simp [ws, ow, this])
      have h1 : ow (WB \ K) v u = wp := by
        funext x
        simp only [ow, wp, Finset.mem_sdiff]
        by_cases hB' : x ∈ WB <;> by_cases hK : x ∈ K <;> simp [hB', hK]
        all_goals exact huv x hK
      have h2 : ow (WB \ K) v ws = v := by
        funext x
        simp only [ow, ws, Finset.mem_sdiff]
        by_cases hB' : x ∈ WB <;> by_cases hK : x ∈ K <;> by_cases hAx : x ∈ WA <;>
          simp [hB', hK, hAx]
        all_goals first | exact huv x hK | exact hcase x hAx hB'
      rw [h1, h2] at this
      exact this.symm
    have f2 : B u wp = B ws v := by
      have := entry_ow hB (WA \ K) (by
        intro x hx hx'
        simp only [Finset.mem_sdiff] at hx
        rcases Finset.mem_union.mp hx' with h | h
        · exact Finset.disjoint_left.mp hdis hx.1 h
        · exact hx.2 h) v u wp (by
        intro x hx
        simp only [Finset.mem_sdiff] at hx
        have : x ∉ WB := fun h => Finset.disjoint_left.mp hdis hx.1 h
        simp [wp, ow, this])
      have h1 : ow (WA \ K) v u = ws := by
        funext x
        simp only [ow, ws, Finset.mem_sdiff]
        by_cases hB' : x ∈ WA <;> by_cases hK : x ∈ K <;> simp [hB', hK]
        all_goals exact huv x hK
      have h2 : ow (WA \ K) v wp = v := by
        funext x
        simp only [ow, wp, Finset.mem_sdiff]
        by_cases hB' : x ∈ WA <;> by_cases hK : x ∈ K <;> by_cases hBx : x ∈ WB <;>
          simp [hB', hK, hBx]
        all_goals first | exact huv x hK | exact hcase x hB' hBx
      rw [h1, h2] at this
      exact this.symm
    rw [e1, e2, f1, f2, mul_comm, sub_self]
  · push Not at hcase
    obtain ⟨x, hxA, hxB, hne⟩ := hcase
    have hxK : x ∉ K := fun h => hne (huv x h)
    have z1 : ∀ w, A u w * B w v = 0 := by
      intro w
      by_cases h1 : A u w = 0
      · simp [h1]
      by_cases h2 : B w v = 0
      · simp [h2]
      exact absurd ((hAf u w h1 x hxA).trans (hBs w v h2 x hxB hxK)) hne
    have z2 : ∀ w, B u w * A w v = 0 := by
      intro w
      by_cases h1 : B u w = 0
      · simp [h1]
      by_cases h2 : A w v = 0
      · simp [h2]
      exact absurd ((hBs u w h1 x hxB hxK).trans (hAf w v h2 x hxA)) hne
    simp [z1, z2]

end QFClsKx
