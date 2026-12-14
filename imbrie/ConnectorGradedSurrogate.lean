import imbrie.ConnectorGradedPositive
import imbrie.ConnectorGradedCount
import imbrie.ConnectorGradedBounds

/-! # Capped and floored connector-graded snapshots

The floor is half the physical test threshold. Each shell is capped at its
own amplitude threshold before the BCH layer is formed.
-/

noncomputable section
open MBL Finset BoundedMBL.Interaction
namespace ImbrieModel.GraphRotation.ConnectorGraded.Surrogate
open ImbrieModel.GraphRotation.ConnectorGraded.Positive GraphFloorResponse Bounds GraphPhysicalClasses
attribute [local instance] Classical.propDecidable
variable {L N : ℕ}

/-- Apply the floor to every window of the principal and the cap to the whole shell. -/
def cappedShell (ε κ α : ℝ) (F : CFamily L) (hi : ℕ) (X : CState F N) : Rows (shells F hi) :=
  fun q t => cap ((ε ^ α) ^ (shells F hi).degree q) (X.rows q.1.val t *
    coefWith (floorInv ((ε ^ κ) ^ F.degree q.1.val / 2)) X.con
      (F.flip q.1.val) (F.left q.1.val) (F.right q.1.val) t q.2)

def snap (ε κ α γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ) : (k : ℕ) → CState (cfamily L N k) N
  | 0 => cinitial γ ω o L N
  | k+1 =>
    let X := snap ε κ α γ ω o L N k
    advanceWith _ _ _ (cut_pos k) (clower L N k) X (cappedShell ε κ α _ (cut (k+1)) X)

theorem cappedShell_eq {ε κ α : ℝ} (he : 0 < ε) {F : CFamily L} {hi : ℕ} (X : CState F N)
    (q : (shells F hi).Label) (t : Config L)
    (floor : X.rows q.1.val t ≠ 0 → ∀ l r, l ≤ F.left q.1.val → F.right q.1.val ≤ r →
      (ε ^ κ) ^ F.degree q.1.val / 2 ≤ |dw X.con (F.flip q.1.val) t l r|)
    (amp : X.rows q.1.val t ≠ 0 →
      |shellRows F hi X q t| ≤ (ε ^ α) ^ (shells F hi).degree q) :
    cappedShell ε κ α F hi X q t = shellRows F hi X q t := by
  have pos := pow_pos (Real.rpow_pos_of_pos he α) ((shells F hi).degree q)
  unfold cappedShell
  by_cases hn : X.rows q.1.val t = 0
  · simp only [shellRows, shell, hn, zero_mul]
    exact cap_eq pos (by simpa using pos.le)
  rw [coefWith_floor _ _ _ _ le_rfl (by positivity) t (floor hn), ← coef_eq]
  exact cap_eq pos (amp hn)

theorem snap_agrees {ε κ α : ℝ} (he : 0 < ε) (γ : ℝ) (ω : Disorder) (o : ℤ) (L N k : ℕ)
    (pass : cpassing γ ω o L N ε κ α k) : snap ε κ α γ ω o L N k = csnapshot γ ω o L N k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [snap, csnapshot, ih pass.1, cadvance_eq]
    congr 1
    funext q t
    apply cappedShell_eq he
    · intro hn l r hl hr
      have h := (pass.2 q.1 t hn).1 l r hl hr
      rw [rpow_nat he.le] at h
      exact le_trans (half_le_self (by positivity)) h
    · exact fun _ => shell_bound he.le pass.2 q t

theorem snap_continuous (ε κ α γ : ℝ) (o : ℤ) (L N k : ℕ) :
    (∀ c s, Continuous fun ω => (snap ε κ α γ ω o L N k).con c s) ∧
      ∀ i s, Continuous fun ω => (snap ε κ α γ ω o L N k).rows i s := by
  induction k with
  | zero =>
    constructor
    · rintro (_ | Y) s
      · change Continuous (fun ω => bareEnergy ω o s)
        unfold bareEnergy field bond
        fun_prop
      · exact Empty.elim Y
    · intro i _
      change Continuous (fun ω => γ * transverse ω (o+i.val))
      unfold transverse
      fun_prop
  | succ k ih =>
    exact advanceWith_continuous (pos := cut_pos k) (h := clower L N k) (fun ω => snap ε κ α γ ω o L N k)
      (fun ω => cappedShell ε κ α (cfamily L N k) (cut (k+1)) (snap ε κ α γ ω o L N k)) ih.1 ih.2
      (fun p s => (cap_smooth _).continuous.comp ((ih.2 _ s).mul (coefWith_continuous _ _ _ _ _
        (GraphFloorResponse.floorInv_smooth _).continuous ih.1 _)))

theorem shell_value {F : CFamily L} {ε : ℝ} (he : 0 < ε) (κ α : ℝ) (hi : ℕ)
    (X : CState F N) (q : (shells F hi).Label) (t : Config L) (hd : 1 ≤ (shells F hi).degree q) :
    |cappedShell ε κ α F hi X q t| ≤ (3 * ε ^ α) ^ (shells F hi).degree q := by
  refine (cap_bounds (pow_pos (Real.rpow_pos_of_pos he α) _) _).1.trans ?_
  rw [mul_pow]
  gcongr
  calc (3:ℝ) = 3 ^ 1 := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hd

section Run
variable {ε κ α γ θ : ℝ} (ω : Disorder) (o : ℤ) (L N : ℕ)
    (he : 0 < ε) (hθ : 2 * (3 * ε ^ α) ≤ θ) (hγ : |γ| ≤ θ)
    (hω : ∀ z, |transverse ω z| ≤ 1)

include he hθ hγ hω

theorem rows_value (k : ℕ) (i : (cfamily L N k).Label) (t : Config L) :
    |(snap ε κ α γ ω o L N k).rows i t| ≤ θ ^ (cfamily L N k).degree i := by
  have θ0 := (abs_nonneg γ).trans hγ
  induction k generalizing t with
  | zero =>
    change |γ * transverse ω (o + i.val)| ≤ θ ^ 1
    rw [abs_mul, pow_one]
    simpa using mul_le_mul hγ (hω _) (abs_nonneg _) ((abs_nonneg _).trans hγ)
  | succ k ih =>
    let F := cfamily L N k
    let X := snap ε κ α γ ω o L N k
    let hi := cut (k+1)
    rcases i with i | ⟨j,c⟩
    · exact ih i.val t
    · have hd := fun q => (cut_pos k).trans (shells_lower F _ hi (clower L N k) q)
      have b := layer_bound (shells F hi) F.toFamily (cappedShell ε κ α F hi X) X.rows
        (fun i => weight (accepted F.toFamily hi i) (j.val+1)) (fun i => θ ^ F.degree i)
        (show 0 ≤ 3 * ε ^ α by positivity) hd (fun q s => shell_value he κ α hi X q s (hd q))
        ih (j.val+1) (fun i => weight_le _ _) c t
      refine b.trans ?_
      change _ ≤ θ ^ (F.degree c.val.1 + (c.val.2.map (shells F hi).degree).sum)
      rw [pow_add]
      gcongr

theorem atoms_value (k : ℕ) (Y : (cfamily L N k).atoms.Label) (t : Config L) :
    |(snap ε κ α γ ω o L N k).atomRows Y t| ≤ θ ^ (cfamily L N k).atoms.degree Y := by
  induction k with
  | zero => exact Empty.elim Y
  | succ k ih =>
    rcases Y with Y | i
    · exact ih Y
    · exact rows_value ω o L N he hθ hγ hω k i.val t

end Run

section Geometry
variable {ε κ α : ℝ} {ω : Disorder} {o : ℤ} {F : CFamily L} {X : CState F N}

/-- A nonzero surrogate shell has a nonzero physical shell at the same state.
Both inverse functions vanish at a zero divisor. -/
theorem physical_ne (he : 0 < ε) (hi : ℕ) (q : (shells F hi).Label) (t : Config L)
    (ne : cappedShell ε κ α F hi X q t ≠ 0) : shellRows F hi X q t ≠ 0 := by
  obtain ⟨i, idx⟩ := q
  have cz (s : ℝ) (hs : 0 < s) : cap s 0 = 0 := cap_eq hs (by simpa using hs.le)
  contrapose! ne
  unfold cappedShell
  apply Eq.trans _ (cz ((ε ^ α) ^ (shells F hi).degree ⟨i,idx⟩) (by positivity))
  congr 1
  simp only [shellRows, shell, coef_eq] at ne
  rcases mul_eq_zero.mp ne with hn | hc
  · simp [hn]
  · apply mul_eq_zero_of_right
    rcases idx with _ | ⟨x,Y⟩ | ⟨j,Y⟩ | ⟨x,j,Y⟩ | ⟨x,j,Y,Z⟩ | ⟨x,j,Y,Z⟩ <;>
      simp only [coefWith, mul_eq_zero, inv_eq_zero, neg_eq_zero] at hc ⊢ <;>
      grind [floorInv_at_zero]

private theorem shell_reads_spin (hi : ℕ) (hG : Good ω o F X) (q : (shells F hi).Label) :
    IntervalGraded.Reads (seg (shellLeft F hi q) (shellRight F hi q))
      (cappedShell ε κ α F hi X q) := by
  obtain ⟨i, idx⟩ := q
  intro t t' agree
  let a := F.flip i.val
  let l₀ := F.left i.val
  let r₀ := F.right i.val
  let wl := (idx.window l₀ r₀).1
  let wr := (idx.window l₀ r₀).2
  have hdw (l r : ℕ) (hl : wl ≤ l) (hr : r ≤ wr) :
      dw X.con a t l r = dw X.con a t' l r := by unfold dw; rw [reset_agree hl hr agree]
  have hdc (c : Con F) (l r : ℕ) (hl : wl ≤ l) (hr : r ≤ wr) :
      dc X.con a t c l r = dc X.con a t' c l r := by unfold dc; rw [reset_agree hl hr agree]
  have inner := window_in (r₀ := r₀) idx le_rfl
  have hn := hG.reads i.val t t' (fun z hz => agree z (mem_seg.mpr
    ⟨inner.1.trans (mem_seg.mp hz).1, (mem_seg.mp hz).2.trans inner.2⟩))
  unfold cappedShell
  rw [hn]
  congr 2
  change coefWith _ X.con a l₀ r₀ t idx = coefWith _ X.con a l₀ r₀ t' idx
  rcases idx with _ | ⟨x,_⟩ | ⟨j,_⟩ | ⟨x,j,_⟩ | ⟨x,j,_,_⟩ | ⟨x,j,_,_⟩ <;>
    simp only [wl,wr,ShellIdx.window] at hdw hdc <;>
    (try have := x.isLt) <;> simp (disch := omega) only [coefWith,lch,rch,hdw,hdc]

private theorem pieces (hG : Good ω o F X) (hi : ℕ) :
    Pieces F.toFamily (shells F hi) F.left F.right (shellLeft F hi) (shellRight F hi)
      X.rows (cappedShell ε κ α F hi X) :=
  { shells_pieces hG hi with greads := shell_reads_spin hi hG }

private theorem good_step (he : 0 < ε) (hG : Good ω o F X) (lo hi : ℕ) (pos : 1 ≤ lo) (h : Lower F.toFamily lo) :
    Good ω o (cnext F hi N) (advanceWith F lo hi pos h X (cappedShell ε κ α F hi X)) where
  bare := hG.bare
  order
    | .inl i => hG.order i.val
    | .inr ⟨_, c⟩ => key_order (pieces (ε := ε) (κ := κ) (α := α) hG hi) _ c
  buffer
    | .inl i => hG.buffer i.val
    | .inr ⟨_, c⟩ => key_mask (pieces (ε := ε) (κ := κ) (α := α) hG hi) _ c
  reads
    | .inl i => hG.reads i.val
    | .inr ⟨j, c⟩ => key_reads (pieces (ε := ε) (κ := κ) (α := α) hG hi)
        (fun i => weight (accepted F.toFamily hi i) (j.val+1)) _ c
  span
    | .inl i, ne => hG.span i.val ne
    | .inr ⟨j, c⟩, ⟨s, ne⟩ => (key_span (pieces (ε := ε) (κ := κ) (α := α) hG hi) hG.span
        (fun q ⟨t, ht⟩ => shells_span hG hi q ⟨t, physical_ne he hi q t ht⟩)
        (fun i => weight (accepted F.toFamily hi i) (j.val+1)) _ c s ne).2
  atomReads
    | .inl Y => hG.atomReads Y
    | .inr i => hG.reads i.val
  atomSpan
    | .inl Y, ne => hG.atomSpan Y ne
    | .inr i, ne => hG.span i.val ne

end Geometry

theorem snap_good {ε : ℝ} (he : 0 < ε) (κ α γ : ℝ) (ω : Disorder) (o : ℤ) (L N k : ℕ) :
    Good ω o (cfamily L N k) (snap ε κ α γ ω o L N k) := by
  induction k with
  | zero => exact good_initial γ ω o L N
  | succ k ih => exact good_step he ih _ _ (cut_pos k) (clower L N k)

open ImbrieModel.GraphRotation.ConnectorGraded.Count

theorem snap_live {ε : ℝ} (he : 0 < ε) (κ α : ℝ) (γ : ℝ) (ω : Disorder) (o : ℤ) (L N k : ℕ) :
    (∀ i, (∃ t, (snap ε κ α γ ω o L N k).rows i t ≠ 0) → Live L N k i) ∧
    (∀ Y, (∃ t, (snap ε κ α γ ω o L N k).atomRows Y t ≠ 0) → LiveAtom L N k Y) := by
  induction k with
  | zero => exact ⟨fun _ _ => trivial, fun Y => Empty.elim (Y : Empty)⟩
  | succ k ih =>
    have hG := snap_good he κ α γ ω o L N k
    refine ⟨?_, ?_⟩
    · rintro (i | ⟨j,c⟩) ⟨t, ne⟩
      · exact ih.1 i.val ⟨t, ne⟩
      · have kn := key_nonzero (pieces (ε := ε) (κ := κ) (α := α) hG (cut (k+1)))
          (fun i => weight (accepted (cfamily L N k).toFamily (cut (k+1)) i) (j.val+1)) _ c t ne
        refine ⟨ih.1 _ kn.1, ?_, (snap_good he κ α γ ω o L N (k+1)).span (.inr ⟨j,c⟩) ⟨t,ne⟩⟩
        intro q hq
        obtain ⟨s,hs⟩ := kn.2.1 q hq
        exact shell_live hG _ (livePair L N k) ih.1 ih.2 q ⟨s,physical_ne he _ q s hs⟩
    · rintro (Y | i) ne
      · exact ih.2 Y ne
      · exact ih.1 i.val ne

end ImbrieModel.GraphRotation.ConnectorGraded.Surrogate
