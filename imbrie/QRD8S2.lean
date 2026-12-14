import imbrie.QRD8Route
import imbrie.QPS2JRun
import imbrie.QPFRowI
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.QPD8bRad

/-! # QRD8S2 · the S2 input of `HighPosRadR` from S2's clock induction (frames of the intermediate run)

`QPS2.itemInv_stZF` (S2's assembled clock induction) is stated for the comparison frames `piR rt x x`,
`piR rt x y` of a route `rt`. The S2 input of `QRD8.highPosRadR_of_frames` (`ItemInvHP`) compares the two
ALL-FROZEN copies at `y` with the frames `π x x`, `π x y` of the intermediate run `M`
(`QRD8.piM`), whose tested births use a point-dependent provider (`Rx y`), so no `RouteG` carries them.
The proof of `itemInv_stZF` reads the route only through `rt.T` (frozen births are columns) and the two frame
tuples. Here:

* `itemInv_stZF_frames`: the same clock induction for ANY two frame tuples `p p'` (proof copied from
  `QPS2.itemInv_stZF`, route replaced by `rtF T cn`, whose only role is `IxG`);
* **`itemInvHP_of_S2`**: at the Type I row (`QPFRow.rowI`), with all births frozen and the real run
  (`fl = id`), S2's three per-clock residuals `OKF`, `PassRes`, `StepRes` on the two copies at frames
  `π x x`, `π x y` give `QRD8.ItemInvHP` with `d_b = dist(π x y b, π x x b)` over the columns `bixG`.
* `highPosRadR_of_S2`: `HighPosRadR` from S4 (`FrozenHP`), S2's residuals, P6 (`EndHP`) and the closure.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators
open ImbrieModel PX PX.PW QPRun

namespace QRD8
open QPT1Price QPRLT1 QPRLK ImbrieModel.SLPolar QUO2aRun QUO2a QPD8b QPFRow QPS2

/-! ## 1. S2's clock induction for arbitrary frame tuples -/

section Gen
variable (ρ : FormalRow)

/-- The route whose only role is its frozen set (`IxG`). -/
def rtF (T : Bix → Prop) (cn : TabMode) : RouteG ρ := ⟨T, cn, ownG ρ⟩

/-- **S2's assembled clock induction (`QPS2.itemInv_stZF`) for any two frame tuples** `p` (base) and `p'`
(moved), distances `d_b = dist(p' b, p b)`, columns `colsAt (bixG ∩ T) j`. -/
theorem itemInv_stZF_frames (fl : (ρ.κ → ℝ) → ℕ → GState ρ.L → GState ρ.L) (T : Bix → Prop)
    (cn : TabMode) (y : ρ.κ → ℝ) (p p' : Bix → Frm ρ.L) (hfl : MetaZF (fl y)) {ε u : ℝ} (hε : 0 ≤ ε)
    (Pf : Bix → ℕ) (φ : Bix → Fin ρ.L → ℝ) (W₀ : ℝ) (hW₀ : 0 ≤ W₀) (θP θS : ℕ → ℝ)
    (hθP : ∀ k, 0 ≤ θP k) (hθS : ∀ k, 0 ≤ θS k) (N : ℕ) (hN : N ≤ ρ.clock)
    (ok : OKF ρ fl T cn y p p' N)
    (hpass : ∀ k (hk : k < N), PassRes (W ρ y).P (stZF ρ fl T cn y p k).Y
      (stZF ρ fl T cn y p' k).Y (ok.okA k hk) (ok.okB k hk) (ok.neA k hk) (ok.neB k hk)
      (I1WTRun.compPrimT ρ.par' (W ρ y).P (stZF ρ fl T cn y p k).F
        (stZF ρ fl T cn y p k).gt (stZF ρ fl T cn y p k).Y.st)
      (I1WTRun.compPrimT ρ.par' (W ρ y).P (stZF ρ fl T cn y p' k).F
        (stZF ρ fl T cn y p' k).gt (stZF ρ fl T cn y p' k).Y.st)
      (Wrun W₀ (thetaPS θP θS) k) (Wrun W₀ (thetaPS θP θS) k * (1 + θP k)) ε u Pf φ
      (colsAt (IxG (rtF ρ T cn)) k) (fun b => dist (p' b) (p b)))
    (hstep : ∀ k (hk : k < N), StepRes (W ρ y).P (zF ρ fl T cn y p k)
      (zF ρ fl T cn y p' k) (ok.nfA k hk) (ok.nfB k hk) (rgF ρ fl T cn y p k)
      (I1OpRun.birthsAt ρ.hist k) T p p' (ownG ρ y) k
      (fun τ => cn k ((I1OpRun.birthsAt ρ.hist k).get τ.1))
      (Wrun W₀ (thetaPS θP θS) k * (1 + θP k)) (Wrun W₀ (thetaPS θP θS) k * (1 + θP k) * (1 + θS k)) ε u Pf φ
      (colsAt (IxG (rtF ρ T cn)) (k + 1)) (fun b => dist (p' b) (p b))) :
    ∀ j ≤ N, ItemInv (Wrun W₀ (thetaPS θP θS) j) ε u Pf φ (colsAt (IxG (rtF ρ T cn)) j)
      (fun b => dist (p' b) (p b)) (stZF ρ fl T cn y p j).Y (stZF ρ fl T cn y p' j).Y := by
  have hθ := thetaPS_nonneg hθP hθS
  refine itemInv_run_cols _ _ W₀ (thetaPS θP θS) N ?_ fun k hk h => ?_
  · rw [colsAt_zero]
    exact itemInv_start_ZF ρ fl T cn (W := W₀) hW₀ hε Pf φ ∅ _ y p p'
  · have hWk := Wrun_nonneg hW₀ hθ k
    have hW1 : 0 ≤ Wrun W₀ (thetaPS θP θS) k * (1 + θP k) := mul_nonneg hWk (by linarith [hθP k])
    have hW2 : Wrun W₀ (thetaPS θP θS) k * (1 + thetaPS θP θS k) =
        Wrun W₀ (thetaPS θP θS) k * (1 + θP k) * (1 + θS k) := by unfold thetaPS; ring
    rw [hW2]
    have h1 := itemInv_passRes (hpass k hk) h
    have h2 := itemInv_metaZF hfl k h1
    have h3 := itemInv_cols_mono hW1 hε (colsAt_mono (IxG (rtF ρ T cn)) (Nat.le_succ k)) h2
    have h4 := itemInv_stepRes (fun b _ => rfl)
      (fun i hT => frz_mem_colsAt ρ (rtF ρ T cn) (lt_of_lt_of_le hk hN) i hT) (hstep k hk) h3
    obtain ⟨hkk, hFF⟩ := stZF_kF ρ fl T cn y (metaZF_k hfl) p p' k
    have hR : rgF ρ fl T cn y p' k = rgF ρ fl T cn y p k := by
      unfold rgF; rw [hkk, hFF]
    rw [stZF_succ_Y, stZF_succ_Y, hR]
    exact h4

end Gen

/-! ## 2. At the Type I row: the S2 input of `HighPosRadR` -/

section Row
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}

/-- The all-frozen real copy of the Type I row is the provider copy with every birth frozen. -/
theorem stZF_rowI_frz (r : RowKey'') (cn : TabMode) (y : coords e → ℝ) (p : Bix → Frm L) (k : ℕ) :
    stZF (rowI F par' γ L e n r) (fun _ _ => id) (fun _ => True) cn y p k =
      runR F par' γ L e r.1 (frzProv p) cn y k := by
  rw [stZF_id]
  show runR F par' γ L e r.1 (mixProv (fun _ => True) (frzProv p) (ownG (rowI F par' γ L e n r) y)) cn y k = _
  congr 1
  funext j q Z
  simp [mixProv]

/-- The frame distance of the intermediate run's frames. -/
def dM (r : RowKey'') (T : Bix → Prop) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode)
    (x y : coords e → ℝ) (b : Bix) : ℝ :=
  dist (show Frm L from piM F par' γ L e r.1 T Rx cn x y b) (show Frm L from piM F par' γ L e r.1 T Rx cn x x b)

theorem dM_nonneg (r : RowKey'') (T : Bix → Prop) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode)
    (x y : coords e → ℝ) (b : Bix) : 0 ≤ dM (F := F) (par' := par') (γ := γ) r T Rx cn x y b :=
  dist_nonneg

/-- **The ring columns carry distance zero** (`piM_ring`). -/
theorem dM_ring (r : RowKey'') (T : Bix → Prop) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode)
    (x y : coords e → ℝ) {b : Bix} (hb : ¬ T b) : dM (F := F) (par' := par') (γ := γ) r T Rx cn x y b = 0 := by
  unfold dM
  rw [piM_ring T Rx cn x y hb]
  exact dist_self _

variable (F par' γ L e n) in
/-- **S2's three per-clock residuals at the pair `(x, y = dil S u x)`** for the two all-frozen real copies of
the Type I row at frames `π x x` (base) and `π x y` (moved): `OKF`, `PassRes`, `StepRes` with the loss
sequences `θP θS ≥ 0`, start weight `W₀`, columns `bixG` read so far. -/
def S2ResHP (r : RowKey'') (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (ε us W₀ : ℝ) (Pf : Bix → ℕ) (φ : Bix → Fin L → ℝ)
    (θP θS : ℕ → ℝ) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
    ∃ ok : OKF (rowI F par' γ L e n r) (fun _ _ => id) (fun _ => True) cn (dil S u x)
        (piM F par' γ L e r.1 T Rx cn x x) (piM F par' γ L e r.1 T Rx cn x (dil S u x)) (jOf F.par e),
      (∀ k (hk : k < jOf F.par e),
        PassRes (W (rowI F par' γ L e n r) (dil S u x)).P
          (stZF (rowI F par' γ L e n r) (fun _ _ => id) (fun _ => True) cn (dil S u x)
            (piM F par' γ L e r.1 T Rx cn x x) k).Y
          (stZF (rowI F par' γ L e n r) (fun _ _ => id) (fun _ => True) cn (dil S u x)
            (piM F par' γ L e r.1 T Rx cn x (dil S u x)) k).Y
          (ok.okA k hk) (ok.okB k hk) (ok.neA k hk) (ok.neB k hk)
          (I1WTRun.compPrimT par' (W (rowI F par' γ L e n r) (dil S u x)).P
            (stZF (rowI F par' γ L e n r) (fun _ _ => id) (fun _ => True) cn (dil S u x)
              (piM F par' γ L e r.1 T Rx cn x x) k).F
            (stZF (rowI F par' γ L e n r) (fun _ _ => id) (fun _ => True) cn (dil S u x)
              (piM F par' γ L e r.1 T Rx cn x x) k).gt
            (stZF (rowI F par' γ L e n r) (fun _ _ => id) (fun _ => True) cn (dil S u x)
              (piM F par' γ L e r.1 T Rx cn x x) k).Y.st)
          (I1WTRun.compPrimT par' (W (rowI F par' γ L e n r) (dil S u x)).P
            (stZF (rowI F par' γ L e n r) (fun _ _ => id) (fun _ => True) cn (dil S u x)
              (piM F par' γ L e r.1 T Rx cn x (dil S u x)) k).F
            (stZF (rowI F par' γ L e n r) (fun _ _ => id) (fun _ => True) cn (dil S u x)
              (piM F par' γ L e r.1 T Rx cn x (dil S u x)) k).gt
            (stZF (rowI F par' γ L e n r) (fun _ _ => id) (fun _ => True) cn (dil S u x)
              (piM F par' γ L e r.1 T Rx cn x (dil S u x)) k).Y.st)
          (Wrun W₀ (thetaPS θP θS) k) (Wrun W₀ (thetaPS θP θS) k * (1 + θP k)) ε us Pf φ
          (colsAt (IxG (rtF (rowI F par' γ L e n r) (fun _ => True) cn)) k)
          (fun b => dist (show Frm L from piM F par' γ L e r.1 T Rx cn x (dil S u x) b)
            (show Frm L from piM F par' γ L e r.1 T Rx cn x x b))) ∧
      (∀ k (hk : k < jOf F.par e),
        StepRes (W (rowI F par' γ L e n r) (dil S u x)).P
          (zF (rowI F par' γ L e n r) (fun _ _ => id) (fun _ => True) cn (dil S u x)
            (piM F par' γ L e r.1 T Rx cn x x) k)
          (zF (rowI F par' γ L e n r) (fun _ _ => id) (fun _ => True) cn (dil S u x)
            (piM F par' γ L e r.1 T Rx cn x (dil S u x)) k)
          (ok.nfA k hk) (ok.nfB k hk)
          (rgF (rowI F par' γ L e n r) (fun _ _ => id) (fun _ => True) cn (dil S u x)
            (piM F par' γ L e r.1 T Rx cn x x) k)
          (I1OpRun.birthsAt (decH r.1.1) k) (fun _ => True)
          (piM F par' γ L e r.1 T Rx cn x x) (piM F par' γ L e r.1 T Rx cn x (dil S u x))
          (ownG (rowI F par' γ L e n r) (dil S u x)) k
          (fun τ => cn k ((I1OpRun.birthsAt (decH r.1.1) k).get τ.1))
          (Wrun W₀ (thetaPS θP θS) k * (1 + θP k))
          (Wrun W₀ (thetaPS θP θS) k * (1 + θP k) * (1 + θS k)) ε us Pf φ
          (colsAt (IxG (rtF (rowI F par' γ L e n r) (fun _ => True) cn)) (k + 1))
          (fun b => dist (show Frm L from piM F par' γ L e r.1 T Rx cn x (dil S u x) b)
            (show Frm L from piM F par' γ L e r.1 T Rx cn x x b)))

/-- **S2's residuals give the S2 input of `HighPosRadR`** (`ItemInvHP` at the weight `Wrun W₀ θ jOf`, columns
`bixG`, distances `dM`). -/
theorem itemInvHP_of_S2 (r : RowKey'') (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {ε us W₀ : ℝ} (hε : 0 ≤ ε) (hW₀ : 0 ≤ W₀)
    (Pf : Bix → ℕ) (φ : Bix → Fin L → ℝ) {θP θS : ℕ → ℝ} (hθP : ∀ k, 0 ≤ θP k) (hθS : ∀ k, 0 ≤ θS k)
    (h : S2ResHP F par' γ L e n r T D S Rx cn ε us W₀ Pf φ θP θS) :
    ItemInvHP F par' γ L e r.1 T D S Rx cn (Wrun W₀ (thetaPS θP θS) (jOf F.par e)) ε us Pf φ
      (IxG (rtF (rowI F par' γ L e n r) (fun _ => True) cn))
      (dM (F := F) (par' := par') (γ := γ) r T Rx cn) := by
  intro x hx u hu hux
  obtain ⟨ok, hpass, hstep⟩ := h x hx u hu hux
  have hI := itemInv_stZF_frames (rowI F par' γ L e n r) (fun _ _ => id) (fun _ => True) cn (dil S u x)
    (piM F par' γ L e r.1 T Rx cn x x) (piM F par' γ L e r.1 T Rx cn x (dil S u x)) metaZF_id hε Pf φ W₀ hW₀
    θP θS hθP hθS (jOf F.par e) le_rfl ok hpass hstep (jOf F.par e) le_rfl
  rw [colsAt_IxG] at hI
  have e1 := stZF_rowI_frz (F := F) (par' := par') (γ := γ) (L := L) (e := e) (n := n) r cn (dil S u x)
    (piM F par' γ L e r.1 T Rx cn x x) (jOf F.par e)
  have e2 := stZF_rowI_frz (F := F) (par' := par') (γ := γ) (L := L) (e := e) (n := n) r cn (dil S u x)
    (piM F par' γ L e r.1 T Rx cn x (dil S u x)) (jOf F.par e)
  rw [← e1, ← e2]
  exact hI

/-- **`HighPosRadR` from S4, S2's residuals, P6 and the closure** (columns `bixG`, weight `Wrun W₀ θ jOf`). -/
theorem highPosRadR_of_S2 (r : RowKey'') (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ) (βF β : coords e → ℝ)
    {ε us W₀ : ℝ} (hε : 0 ≤ ε) (hW₀ : 0 ≤ W₀) (Pf : Bix → ℕ) (φ : Bix → Fin L → ℝ) {θP θS : ℕ → ℝ}
    (hθP : ∀ k, 0 ≤ θP k) (hθS : ∀ k, 0 ≤ θS k)
    {Me : Bix → (coords e → ℝ) → coords e → ℝ} {N : Bix → coords e → ℝ}
    (hfro : FrozenHP F par' γ L e r.1 T D S Rx cn m₁ βF)
    (hS2 : S2ResHP F par' γ L e n r T D S Rx cn ε us W₀ Pf φ θP θS)
    (hend : EndHP D S (IxG (rtF (rowI F par' γ L e n r) (fun _ => True) cn))
      (dM (F := F) (par' := par') (γ := γ) r T Rx cn) Me)
    (hprod : ∀ b ∈ IxG (rtF (rowI F par' γ L e n r) (fun _ => True) cn), ∀ y ∈ D, ∀ c ∈ S,
      2 * Wrun W₀ (thetaPS θP θS) (jOf F.par e) * ε ^ (us * (Pf b : ℝ)) * Me b y c ≤ N b c)
    (hclos : ∀ c ∈ S, βF c + ∑ b ∈ IxG (rtF (rowI F par' γ L e n r) (fun _ => True) cn), N b c ≤ β c) :
    HighPosRadR F par' γ L e r.1 T D S Rx cn m₁ β :=
  highPosRadR_of_frames T D S Rx cn m₁ βF β (Wrun_nonneg hW₀ (thetaPS_nonneg hθP hθS) _) hε hfro
    (itemInvHP_of_S2 r T D S Rx cn hε hW₀ Pf φ hθP hθS hS2)
    (fun x y b _ => dM_nonneg r T Rx cn x y b) hend hprod hclos

end Row

end QRD8
