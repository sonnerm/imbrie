import imbrie.QPBXEncF
import imbrie.QPBXEncFChkFix
import imbrie.QPBXEncG
import imbrie.QPBXMEx
import imbrie.QPBXTCLinkF3
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPCodexCellRule
import imbrie.QPCodexRotationMask
import imbrie.QPCodexRotationSpine
import imbrie.QPLiveMRed
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QREB
import imbrie.QRM1Occ
import imbrie.QREncLabels
import imbrie.QXFinal3

/-! # QREBGuide · W5 (M3): the owner rotation ports cost at most `618 n` along EVERY guide

Round of 2026-12-09, item W5 of `QREB_workorder.md`; log `QR_EB_log.md`, section "W5". New file
only.

The window of pass 1 along a guide `g` (`costF3`) is the sum of the hulls of all its ports: slot
ports (mismatches between the running label and the slot targets), leaf ports, colleague jumps
and the rotation ports of `conj` nodes. Under `cellsR` (one owner per rotation clock) a rotation
port is emitted only at the owner of its clock, and its charge lies in the owner's mask.

* `hullSum_le_runs`: the groups of a charge inside `ndS T ⊆ img N`, tracked on the root window
  `W`, have total hull at most `|runsMeet N W|` (the hulls are disjoint intervals inside the runs
  of `N` that meet `W`).
* `rotWin`: the window of the rotation ports of a guide (both sides), as a rotation fold.
* `rotWin_le_runs`: for EVERY guide and every physical labelling,
  `rotWin ≤ 2 Σ_{s<j} |runsMeet N_s W|` (owner uniqueness, `ndS Tall_s ⊆ N_s`).
* `rotWin_le_grade` (F3) and `rotWin_le_gradeg` (generic record): `rotWin ≤ 618 n` at a capped
  shell, by `tracked_birth_mass_F3(g)`.
* `OffRotWinR`: the open leaf of M3 after the rotation ports are paid: some guide has
  `costF3 ≤ rotWin + K n`. It is sandwiched: `offRot_of_guideWinR` (`GuideWinR K → OffRotWinR K`)
  and `guideWinR_of_offRot` (`OffRotWinR K → GuideWinR (K + 618)`), hence
  `labelBoundR_of_offRot` (`OffRotWinR 34382 → LabelBoundR 35000`). Siblings `…g` at a constant
  record.

The paper verdict on `OffRotWinR` (slot mismatches from non-owner rotations, the hull of slot
ports) is in the log. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX QPRun QPT2Cat QPT2Cover QPBXT QPBXTC CLEx
open QPBXEncF QPBXEncFChk QPBXEncG QPBXTCLink
open QXFinal3 QPCodex.CellRule QPCodex.RotationMask QPCodex.RotationSpine
open QREnc QPBXM QPLiveM

namespace QREBGuide

variable {L : ℕ}

/-! ## 1. The hull of a split charge inside the runs of a cell set -/

/-- The window of the ports of a charge split by the runs of `A`. -/
def hullSum (A ch : Finset ℤ) : ℕ := ∑ G ∈ grp A ch, QPBXFlow.hullLen G

theorem winL_portsG_eq (c : ℤ) (A ch : Finset ℤ) :
    QPBXFlow.winL (portsG c A ch) = hullSum A ch := winL_portsG c A ch

/-- The hull interval of a finite set of integers. -/
def hullI (G : Finset ℤ) : Finset ℤ :=
  if h : G.Nonempty then Finset.Icc (G.min' h) (G.max' h) else ∅

theorem hullLen_eq_card (G : Finset ℤ) : QPBXFlow.hullLen G = (hullI G).card := by
  unfold QPBXFlow.hullLen hullI
  split_ifs with h
  · rw [Int.card_Icc]
    have := G.min'_le_max' h
    omega
  · rfl

private theorem sameRun_of_Icc {A : Finset ℤ} {a b u v : ℤ} (hab : sameRun A a b) (hle : a ≤ b)
    (hu : u ∈ Finset.Icc a b) (hv : v ∈ Finset.Icc a b) : sameRun A u v := by
  rw [Finset.mem_Icc] at hu hv
  intro w h1 h2
  apply hab w
  · have : min a b = a := min_eq_left hle
    rw [this]
    have := min_le_iff.mp h1
    omega
  · have : max a b = b := max_eq_right hle
    rw [this]
    have := le_max_iff.mp h2
    omega

/-- Every point of a group's hull is in the same run of `A` as every point of the group. -/
private theorem hull_sameRun {A ch G : Finset ℤ} (hG : G ∈ grp A ch) (hne : G.Nonempty)
    {w : ℤ} (hw : w ∈ hullI G) {y : ℤ} (hy : y ∈ G) : sameRun A w y := by
  simp only [grp, Finset.mem_image] at hG
  obtain ⟨x, -, rfl⟩ := hG
  have hmin := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
  have hmax := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
  have hab : sameRun A (Finset.min' _ hne) (Finset.max' _ hne) :=
    QPBXEncFRec.sameRun_trans (QPBXEncFRec.sameRun_symm hmin) hmax
  have hle := Finset.min'_le_max' _ hne
  unfold hullI at hw
  simp only [hne, ↓reduceDIte] at hw
  have hyI : y ∈ Finset.Icc (Finset.min' _ hne) (Finset.max' _ hne) :=
    Finset.mem_Icc.2 ⟨Finset.min'_le _ _ hy, Finset.le_max' _ _ hy⟩
  exact sameRun_of_Icc hab hle hw hyI

private theorem hullI_sub {A ch G : Finset ℤ} (hG : G ∈ grp A ch) : hullI G ⊆ A := by
  intro w hw
  by_cases hne : G.Nonempty
  · have h := hull_sameRun hG hne hw (Finset.min'_mem _ hne)
    exact h w (min_le_left _ _) (le_max_left _ _)
  · simp [hullI, hne] at hw

private theorem hullI_disj {A ch G G' : Finset ℤ} (hG : G ∈ grp A ch) (hG' : G' ∈ grp A ch)
    (hne : G ≠ G') : Disjoint (hullI G) (hullI G') := by
  rw [Finset.disjoint_left]
  intro w hw hw'
  have hn : G.Nonempty := by
    by_contra h
    simp [hullI, h] at hw
  have hn' : G'.Nonempty := by
    by_contra h
    simp [hullI, h] at hw'
  have h1 := hull_sameRun hG hn hw (Finset.min'_mem _ hn)
  have h2 := hull_sameRun hG' hn' hw' (Finset.min'_mem _ hn')
  have h12 := QPBXEncFRec.sameRun_trans (QPBXEncFRec.sameRun_symm h1) h2
  -- `min' G'` is in `G` as well, contradicting disjointness
  have hd := QPBXEncFRec.grp_disj_of_ne hG hG' hne
  have hmem : G'.min' hn' ∈ G := by
    simp only [grp, Finset.mem_image] at hG hG'
    obtain ⟨x, -, rfl⟩ := hG
    obtain ⟨y, -, rfl⟩ := hG'
    have hm := Finset.mem_filter.1 (Finset.min'_mem _ hn)
    have hm' := Finset.mem_filter.1 (Finset.min'_mem _ hn')
    exact Finset.mem_filter.2 ⟨hm'.1, QPBXEncFRec.sameRun_trans hm.2 h12⟩
  exact Finset.disjoint_left.1 hd hmem (Finset.min'_mem _ hn')

private theorem img_card' (S : Finset (Fin L)) : (img S).card = S.card := by
  have he : img S = S.image (fun i : Fin L => (i.val : ℤ)) := by
    ext x
    exact QPBXBitsGeo.mem_img'.trans Finset.mem_image.symm
  rw [he]
  refine Finset.card_image_of_injective S (f := fun i : Fin L => (i.val : ℤ)) ?_
  intro a b h
  change (a.val : ℤ) = (b.val : ℤ) at h
  exact Fin.ext (by exact_mod_cast h)

private theorem sameRun_mono {A B : Finset ℤ} (h : A ⊆ B) {x y : ℤ} (hr : sameRun A x y) :
    sameRun B x y := fun w h1 h2 => h (hr w h1 h2)

/-- **The groups of a tracked charge inside `ndS T ⊆ img N` cost at most the runs of `N` meeting
the tracked window.** -/
theorem hullSum_le_runs (N W : Finset (Fin L)) {A ch : Finset ℤ} (hA : A ⊆ img N) (hch : ch ⊆ A)
    (hW : ch ⊆ img W) : hullSum A ch ≤ (runsMeet N W).card := by
  unfold hullSum
  simp_rw [hullLen_eq_card]
  rw [← Finset.card_biUnion (fun G hG G' hG' hne => hullI_disj hG hG' hne)]
  rw [← img_card']
  apply Finset.card_le_card
  intro w hw
  obtain ⟨G, hG, hwG⟩ := Finset.mem_biUnion.1 hw
  have hne : G.Nonempty := by
    by_contra h
    simp [hullI, h] at hwG
  have hwA := hullI_sub hG hwG
  obtain ⟨i, hi, rfl⟩ := QPBXBitsGeo.mem_img'.1 (hA hwA)
  have hyG := Finset.min'_mem _ hne
  have hyc : G.min' hne ∈ ch := QPBXEncFInj.mem_grp_sub hG hyG
  obtain ⟨k, hk, hke⟩ := QPBXBitsGeo.mem_img'.1 (hW hyc)
  obtain ⟨k', hk', hke'⟩ := QPBXBitsGeo.mem_img'.1 (hA (hch hyc))
  have hkk : k' = k := Fin.ext (by have := hke.trans hke'.symm; omega)
  subst hkk
  refine QPBXBitsGeo.mem_img'.2 ⟨i, Finset.mem_filter.2 ⟨hi, k', Finset.mem_inter.2 ⟨hk, hk'⟩, ?_⟩, rfl⟩
  have hr := hull_sameRun hG hne hwG hyG
  rw [← hke'] at hr
  exact sameRun_mono hA hr

/-! ## 2. The rotation ports of a guide -/

/-- **The window of the rotation ports of a guide** (both sides of every `conj`), under a cell
map. It is exactly the window contribution of the `conj` ports of `flF3` (`winL_portsG_eq`). -/
def rotWin (cells : Cells L) (U : Finset ℤ) (g : Gd) : LEx L → List ℕ → ℕ :=
  rotationCharge (fun p T R => hullSum (ndS T) (g.chI p ∩ mask T (cells p) U R) +
    hullSum (ndS T) (g.chO p ∩ mask T (cells p) U R)) U

/-- The fold, compared only at the `conj` positions of a fixed term. -/
theorem rotationCharge_le_at (f h : List ℕ → Op L → Finset ℤ → ℕ) (U : Finset ℤ) (τ : LEx L)
    (hfh : ∀ q T S z z' a, atP τ q = some (.un (.conj T) S z z' a) →
      f q T (img S ∪ reachF U a) ≤ h q T (img S ∪ reachF U a)) :
    ∀ (a : LEx L) (p : List ℕ), atP τ p = some a → rotationCharge f U a p ≤ rotationCharge h U a p
  | .opq _, _, _ => le_rfl
  | .un k S z z' a, p, hp => by
      have hc : atP τ (p ++ [0]) = some a := by
        rw [atP_append p τ _ [0] hp]
        simp [atP, atP_nil]
      refine Nat.add_le_add ?_ (rotationCharge_le_at f h U τ hfh a (p ++ [0]) hc)
      cases k with
      | conj T => exact hfh p T S z z' a hp
      | _ => exact le_rfl
  | .word c S0 z0 z0' a0 m S z z' as, p, hp => by
      have h0 : atP τ (p ++ [0]) = some a0 := by
        rw [atP_append p τ _ [0] hp]
        simp [atP, atP_nil]
      refine Nat.add_le_add (rotationCharge_le_at f h U τ hfh a0 _ h0)
        (Finset.sum_le_sum fun k _ => rotationCharge_le_at f h U τ hfh (as k) _ ?_)
      rw [atP_append p τ _ [k.val + 1] hp]
      simp [atP, atP_nil, k.isLt]

/-! ## 3. One position per clock -/

private theorem rc_zero (clk : Clocks) (s : ℕ) (f : List ℕ → Op L → Finset ℤ → ℕ)
    (hf : ∀ q T R, clk q ≠ some s → f q T R = 0) (U : Finset ℤ) :
    ∀ (a : LEx L) (p : List ℕ), (∀ r, clk (p ++ r) ≠ some s) → rotationCharge f U a p = 0
  | .opq _, _, _ => rfl
  | .un k S z z' a, p, h => by
      have hc := rc_zero clk s f hf U a (p ++ [0]) (fun r => by simpa using h (0 :: r))
      change _ + rotationCharge f U a (p ++ [0]) = 0
      rw [hc, Nat.add_zero]
      cases k with
      | conj T => exact hf p T _ (by simpa using h [])
      | _ => rfl
  | .word _ _ _ _ a m _ _ _ as, p, h => by
      change rotationCharge f U a (p ++ [0]) + ∑ k, rotationCharge f U (as k) (p ++ [k.val + 1]) = 0
      rw [rc_zero clk s f hf U a _ (fun r => by simpa using h (0 :: r))]
      simp only [Nat.zero_add]
      exact Finset.sum_eq_zero fun k _ =>
        rc_zero clk s f hf U (as k) _ (fun r => by simpa using h ((k.val + 1) :: r))

private theorem rc_one (clk : Clocks) (s X : ℕ) (f : List ℕ → Op L → Finset ℤ → ℕ)
    (hf : ∀ q T R, clk q ≠ some s → f q T R = 0) (hX : ∀ q T R, f q T R ≤ X) (U : Finset ℤ) :
    ∀ (a : LEx L) (p q : List ℕ), (∀ r, clk (p ++ r) = some s → r = q) →
      rotationCharge f U a p ≤ X
  | .opq _, _, _, _ => Nat.zero_le _
  | .un k S z z' a, p, q, h => by
      change _ + rotationCharge f U a (p ++ [0]) ≤ X
      cases q with
      | nil =>
        rw [rc_zero clk s f hf U a _ (fun r hr => by
          have := h (0 :: r) (by simpa using hr)
          cases this), Nat.add_zero]
        cases k with
        | conj T => exact hX p T (img S ∪ reachF U a)
        | _ => exact Nat.zero_le _
      | cons i q =>
        have hp : clk p ≠ some s := fun hp => by
          have := h [] (by simpa using hp)
          cases this
        have hc := rc_one clk s X f hf hX U a (p ++ [0]) q
          fun r hr => (List.cons.inj (h (0 :: r) (by simpa using hr))).2
        cases k with
        | conj T =>
          change f p T (img S ∪ reachF U a) + rotationCharge f U a (p ++ [0]) ≤ X
          rw [hf p T _ hp, Nat.zero_add]
          exact hc
        | _ => simpa using hc
  | .word _ _ _ _ a m _ _ _ as, p, q, h => by
      change rotationCharge f U a (p ++ [0]) + ∑ k, rotationCharge f U (as k) (p ++ [k.val + 1]) ≤ X
      cases q with
      | nil =>
        have hz : ∀ (i : ℕ) (e : LEx L), rotationCharge f U e (p ++ [i]) = 0 := fun i e =>
          rc_zero clk s f hf U e _ fun r hr => by
            have := h (i :: r) (by simpa using hr)
            cases this
        simp [hz]
      | cons i q =>
        have hz : ∀ {k : ℕ}, k ≠ i → ∀ (e : LEx L), rotationCharge f U e (p ++ [k]) = 0 :=
          fun hk e => rc_zero clk s f hf U e _ fun r hr =>
            hk (List.cons.inj (h (_ :: r) (by simpa using hr))).1
        cases i with
        | zero =>
          have hc := rc_one clk s X f hf hX U a (p ++ [0]) q
            fun r hr => (List.cons.inj (h (0 :: r) (by simpa using hr))).2
          have hs : ∑ k : Fin m, rotationCharge f U (as k) (p ++ [k.val + 1]) = 0 :=
            Finset.sum_eq_zero fun k _ => hz (Nat.succ_ne_zero _) (as k)
          rw [hs, Nat.add_zero]
          exact hc
        | succ i =>
          rw [hz (Nat.zero_ne_add_one i), Nat.zero_add]
          by_cases hi : i < m
          · let k : Fin m := ⟨i, hi⟩
            rw [Finset.sum_eq_single k]
            · exact rc_one clk s X f hf hX U (as k) (p ++ [i + 1]) q
                fun r hr => (List.cons.inj (h ((i + 1) :: r) (by simpa using hr))).2
            · intro l _ hl
              exact hz (fun he => hl (Fin.ext (Nat.succ.inj he))) _
            · simp
          · rw [Finset.sum_eq_zero (fun k _ => hz (by have := k.isLt; omega) (as k))]
            exact Nat.zero_le _

/-- **A price supported on the positions of one clock, with a single position, is paid once.** -/
theorem rotationCharge_le_single (clk : Clocks) (s X : ℕ) (f : List ℕ → Op L → Finset ℤ → ℕ)
    (hf : ∀ q T R, clk q ≠ some s → f q T R = 0) (hX : ∀ q T R, f q T R ≤ X)
    (hs : SinglePosition clk s) (U : Finset ℤ) (a : LEx L) : rotationCharge f U a [] ≤ X := by
  obtain ⟨q, hq⟩ := hs
  exact rc_one clk s X f hf hX U a [] q fun r hr => by simpa using hq r (by simpa using hr)

/-! ## 4. The physical bound, for every guide -/

section Physical
variable (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (cut : Note L → Bool)
local notation "W" => rootS (texShellAtC F γ ω L j i t)
local notation "N" => newCells F γ ω L
local notation "clk" => physicalClock F γ L ω j i t cut

private theorem mask_empty (T : Op L) (U R : Finset ℤ) : mask T ∅ U R = ∅ := by
  ext x
  simp [mask, keptSites, runsMeet, img]

/-- At a `conj` position of a physical labelling, each side of the rotation ports costs at most
the runs of the revised cells meeting the root window. -/
theorem side_le_runs {τ : CLEx L} (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t))
    (hU : usubF (toL τ) = img W) (ch : Finset ℤ) (q : List ℕ) {T : Op L} {S : Finset (Fin L)}
    {z z' : Config L} {a : LEx L} (hq : atP (toL τ) q = some (.un (.conj T) S z z' a)) :
    hullSum (ndS T) (ch ∩ mask T (cellsR F γ L ω j i t cut q) (usubF (toL τ))
        (img S ∪ reachF (usubF (toL τ)) a)) ≤
      (runsMeet (cellsR F γ L ω j i t cut q) W).card := by
  rcases cellsR_or F γ L ω j i t cut q with hc | hc
  · obtain ⟨s, -, -, hV, hN⟩ := rotation_at_position F γ L ω j i t cut hτ q hq
    rw [hc, hN]
    have hA : ndS T ⊆ img (N s) := by
      rw [hV]
      exact QPBXEncFNest.ndS_Tall_run F γ ω L s
    refine hullSum_le_runs (N s) W hA ?_ ?_
    · intro x hx
      exact (Finset.mem_inter.1 (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).1).2
    · intro x hx
      have := (Finset.mem_inter.1 (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).1).1
      rwa [hU] at this
  · rw [hc, mask_empty, Finset.inter_empty]
    simp [hullSum, grp]

/-- **The rotation ports of every guide** cost at most twice the newborn runs meeting the root
window, summed over the earlier clocks. -/
theorem rotWin_le_runs {τ : CLEx L} (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t))
    (hU : usubF (toL τ) = img W) (g : Gd) :
    rotWin (cellsR F γ L ω j i t cut) (usubF (toL τ)) g (toL τ) [] ≤
      2 * ∑ s ∈ range j, (runsMeet (N s) W).card := by
  -- step 1: compare with the run price at every conj position
  unfold rotWin
  have h1 := rotationCharge_le_at
    (fun p T R => hullSum (ndS T) (g.chI p ∩ mask T (cellsR F γ L ω j i t cut p) (usubF (toL τ)) R) +
      hullSum (ndS T) (g.chO p ∩ mask T (cellsR F γ L ω j i t cut p) (usubF (toL τ)) R))
    (fun q _ _ => 2 * (runsMeet (cellsR F γ L ω j i t cut q) W).card) (usubF (toL τ)) (toL τ)
    (fun q T S z z' a hq => by
      have hI := side_le_runs F γ L ω j i t cut hτ hU (g.chI q) q hq
      have hO := side_le_runs F γ L ω j i t cut hτ hU (g.chO q) q hq
      show _ + _ ≤ 2 * _
      omega) (toL τ) [] (atP_nil _)
  refine h1.trans ?_
  -- step 2: the run price is a sum over clocks of single-position prices
  have hlt : ∀ p s, clk p = some s → s < j :=
    clockAt_lt cut _ (QPCodex.rotationTrace_texShellAtC F γ ω L j i t)
  have h2 := QRM1.rotationCharge_mono
    (fun q _ _ => 2 * (runsMeet (cellsR F γ L ω j i t cut q) W).card)
    (fun q T R => ∑ s ∈ range j,
      (if dedupClock clk q = some s then 2 * (runsMeet (N s) W).card else 0))
    (fun q T R => by
      show 2 * (runsMeet (cellsR F γ L ω j i t cut q) W).card ≤ _
      unfold cellsR ownedCells
      cases hd : dedupClock clk q with
      | none => simp [runsMeet]
      | some s0 =>
        have hs0 : s0 < j := hlt q s0 (dedupClock_some hd).1
        rw [Finset.sum_eq_single s0]
        · simp
        · intro b _ hb
          simp [Ne.symm hb]
        · intro hb
          exact absurd (Finset.mem_range.2 hs0) hb)
    (usubF (toL τ)) (toL τ) []
  refine h2.trans ?_
  rw [rotationCharge_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  refine rotationCharge_le_single (dedupClock clk) s _ _ ?_ ?_ (single_dedup clk s) _ _
  · intro q T R hq
    simp [hq]
  · intro q T R
    split <;> omega

end Physical

/-! ## 5. At a capped F3 shell -/

section Budget
variable {P : DisorderLaw} {q : Par} {γ : ℝ}
local notation "F" => F3 P q
local notation "Yref" => YRuleF3CO (P := P) (q := q) γ

/-- **OWNER-PORTS**: along every guide, the rotation ports of a surviving capped F3 term cost at
most `618 n`. -/
theorem rotWin_le_grade (hγ : (F3 P q).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (hf : CapFail F γ L ω j i t)
    (cut : Note L → Bool) {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t)) (g : Gd) :
    rotWin (cellsR F γ L ω j i t cut) (usubF (toL τ)) g (toL τ) [] ≤ 618 * grade F γ ω L j i := by
  have hU := QPCodex.tracked_eq_rootWindow (QXFinal.legal_X P.densityBound hγ) hf.1 j i t cut hτ
  have h1 := rotWin_le_runs F γ L ω j i t cut hτ hU g
  have hb := QPCodex.tracked_birth_mass_F3 hγ j i t hf
  have hb' : ∑ s ∈ range j, (runsMeet (newCells F γ ω L s) (rootS (texShellAtC F γ ω L j i t))).card ≤
      309 * grade F γ ω L j i := by exact_mod_cast hb
  omega

variable (P q γ) in
/-- **M3 after the rotation ports** (open leaf): on every surviving capped term some guide has a
window at most its own rotation ports plus `K n`. -/
def OffRotWinR (K : ℕ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpR Yref) L ω j i t,
      ∃ g : Gd, costF3 (cellsR F γ L ω j i t (YRuleC.cut Yref L ω j i t))
        (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
        (fun (σ : SInfo L) (_ : KRow) => YRuleC.keep Yref L ω j i t τ σ)
        (CD.lo (key F γ ω L j i) + 1) (toL τ) g ≤
          rotWin (cellsR F γ L ω j i t (YRuleC.cut Yref L ω j i t)) (usubF (toL τ)) g (toL τ) [] +
            K * grade F γ ω L j i

/-- `OffRotWinR` is no stronger than the guide form at the same constant. -/
theorem offRot_of_guideWinR {K : ℕ} (h : QREB.GuideWinR P q γ K) : OffRotWinR P q γ K := by
  intro L ω j i t hf τ hτ
  obtain ⟨g, hg⟩ := h L ω j i t hf τ hτ
  exact ⟨g, hg.trans (Nat.le_add_left _ _)⟩

/-- **`OffRotWinR K` gives the guide form at `K + 618`.** -/
theorem guideWinR_of_offRot (hγ : (F3 P q).InRange γ) {K w : ℕ} (h : OffRotWinR P q γ K)
    (hw : K + 618 ≤ w) : QREB.GuideWinR P q γ w := by
  intro L ω j i t hf τ hτ
  obtain ⟨g, hg⟩ := h L ω j i t hf τ hτ
  refine ⟨g, hg.trans ?_⟩
  have hr := rotWin_le_grade hγ i t hf (YRuleC.cut Yref L ω j i t) (List.mem_filter.mp hτ).1 g
  have := Nat.mul_le_mul_right (grade F γ ω L j i) hw
  rw [Nat.add_mul] at this
  omega

/-- **M3 from the off-rotation leaf** at `34382 = 35000 − 618`. -/
theorem labelBoundR_of_offRot (hγ : (F3 P q).InRange γ) (h : OffRotWinR P q γ 34382) :
    LabelBoundR P q γ 35000 :=
  (QREB.labelBoundR_iff_guide P q γ 35000).2 (guideWinR_of_offRot hγ h (by norm_num))

end Budget

/-! ## 6. Generic siblings at a constant record -/

section G
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec] {P : DisorderLaw} {q : Par} {γ : ℝ}
local notation "F" => (F3g Crec) P q
local notation "Yref" => YRuleF3COg Crec (P := P) (q := q) γ

theorem rotWin_le_gradeg (hγ : (F3g Crec P q).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (hf : CapFail F γ L ω j i t)
    (cut : Note L → Bool) {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t)) (g : Gd) :
    rotWin (cellsR F γ L ω j i t cut) (usubF (toL τ)) g (toL τ) [] ≤ 618 * grade F γ ω L j i := by
  have hU := QPCodex.tracked_eq_rootWindow (QXFinal.legal_X P.densityBound hγ) hf.1 j i t cut hτ
  have h1 := rotWin_le_runs F γ L ω j i t cut hτ hU g
  have hb := QPCodex.tracked_birth_mass_F3g (Crec := Crec) hγ j i t hf
  have hb' : ∑ s ∈ range j, (runsMeet (newCells F γ ω L s) (rootS (texShellAtC F γ ω L j i t))).card ≤
      309 * grade F γ ω L j i := by exact_mod_cast hb
  omega

variable (P q γ) in
def OffRotWinRg (K : ℕ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpR Yref) L ω j i t,
      ∃ g : Gd, costF3 (cellsR F γ L ω j i t (YRuleC.cut Yref L ω j i t))
        (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
        (fun (σ : SInfo L) (_ : KRow) => YRuleC.keep Yref L ω j i t τ σ)
        (CD.lo (key F γ ω L j i) + 1) (toL τ) g ≤
          rotWin (cellsR F γ L ω j i t (YRuleC.cut Yref L ω j i t)) (usubF (toL τ)) g (toL τ) [] +
            K * grade F γ ω L j i

omit [QRPC.Adm Crec] in
theorem offRot_of_guideWinRg {K : ℕ} (h : QREB.GuideWinRg Crec P q γ K) :
    OffRotWinRg Crec P q γ K := by
  intro L ω j i t hf τ hτ
  obtain ⟨g, hg⟩ := h L ω j i t hf τ hτ
  exact ⟨g, hg.trans (Nat.le_add_left _ _)⟩

theorem guideWinR_of_offRotg (hγ : (F3g Crec P q).InRange γ) {K w : ℕ}
    (h : OffRotWinRg Crec P q γ K) (hw : K + 618 ≤ w) : QREB.GuideWinRg Crec P q γ w := by
  intro L ω j i t hf τ hτ
  obtain ⟨g, hg⟩ := h L ω j i t hf τ hτ
  refine ⟨g, hg.trans ?_⟩
  have hr := rotWin_le_gradeg Crec hγ i t hf (YRuleC.cut Yref L ω j i t) (List.mem_filter.mp hτ).1 g
  have := Nat.mul_le_mul_right (grade F γ ω L j i) hw
  rw [Nat.add_mul] at this
  omega

theorem labelBoundRg_of_offRot (hγ : (F3g Crec P q).InRange γ) (h : OffRotWinRg Crec P q γ 34382) :
    LabelBoundRg Crec P q γ 35000 :=
  (QREB.labelBoundRg_iff_guide Crec P q γ 35000).2 (guideWinR_of_offRotg Crec hγ h (by norm_num))

end G
end QREBGuide
