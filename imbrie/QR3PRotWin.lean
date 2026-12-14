import imbrie.QR3PFrozen

/-! # QR3PRotWin: the rotation-port window of every guide from the ply (item 3)

`QR3P.rotWin3PLe`: the 3′ sibling of `QREBGuide.rotWin_le_gradeg`, with the ply in place of the
dedup step. Per conj position the hulls lie in the cells of that position; the position count of a
site is the ply.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPT2Code QPBXT QPBXTC CLEx
open QPBXEncF QPBXEncFChk QPBXEncG QPGateC QPBXTCLink QPBXTCStop QPMerge QPSpine QPGeoFz QPBXTCCertP
open QXFinal3 QPCodex.CellRule QPCodex.CellAsm QPCodex.RotationMask QPCodex.RotationSpine
open QPCodex.ShellAddress QREnc QPBXM QPLiveM
open QREBRot QREBAnc QREBRotC

namespace QR3P

variable {L : ℕ}

theorem rw3_img_mono {C N : Finset (Fin L)} (h : C ⊆ N) : img C ⊆ img N := by
  intro z hz
  obtain ⟨s, hs, rfl⟩ := QPBXBitsGeo.mem_img'.1 hz
  exact QPBXBitsGeo.mem_img'.2 ⟨s, h hs, rfl⟩

theorem rw3_sameRun_mono {A B : Finset ℤ} (h : A ⊆ B) {x y : ℤ} (hr : sameRun A x y) :
    sameRun B x y := fun w h1 h2 => h (hr w h1 h2)

/-- The hull of a charge inside the whole-run-closed cell set `C ⊆ N` costs at most the sites of
the runs of `N` meeting `W` that lie in `C`. -/
theorem rw3_hull (N C W : Finset (Fin L)) (hC : C ⊆ N)
    (hcl : ∀ x ∈ C, ∀ y ∈ N, sameRun (img N) ((x.val : ℕ) : ℤ) ((y.val : ℕ) : ℤ) → y ∈ C)
    {A ch : Finset ℤ} (hA : A ⊆ img N) (hch : ch ⊆ A) (hchC : ch ⊆ img C) (hW : ch ⊆ img W) :
    QREBGuide.hullSum A ch ≤ (runsMeet N W ∩ C).card := by
  have hgrp : grp A ch = grp (A ∩ img C) ch := by
    unfold grp
    refine Finset.image_congr (fun x hx => ?_)
    have hx' : x ∈ ch := hx
    refine Finset.filter_congr (fun y hy => ⟨fun h => ?_, fun h => rw3_sameRun_mono
      Finset.inter_subset_left h⟩)
    intro w h1 h2
    have hwA := h w h1 h2
    refine Finset.mem_inter.2 ⟨hwA, ?_⟩
    obtain ⟨k, hk, hke⟩ := QPBXBitsGeo.mem_img'.1 (hA hwA)
    obtain ⟨a', ha', hae⟩ := QPBXBitsGeo.mem_img'.1 (hchC hx')
    have hrun : sameRun (img N) ((a'.val : ℕ) : ℤ) ((k.val : ℕ) : ℤ) := by
      intro w' h1' h2'
      apply hA
      apply h w'
      · rw [hae, hke] at h1'
        omega
      · rw [hae, hke] at h2'
        omega
    have hkC : k ∈ C := hcl a' ha' k hk hrun
    exact QPBXBitsGeo.mem_img'.2 ⟨k, hkC, hke⟩
  have heq : QREBGuide.hullSum A ch = QREBGuide.hullSum (A ∩ img C) ch := by
    unfold QREBGuide.hullSum
    rw [hgrp]
  rw [heq]
  refine (QREBGuide.hullSum_le_runs C W Finset.inter_subset_right
    (fun z hz => Finset.mem_inter.2 ⟨hch hz, hchC hz⟩) hW).trans (Finset.card_le_card ?_)
  intro x hx
  obtain ⟨hxC, y, hy, hr⟩ := Finset.mem_filter.1 hx
  obtain ⟨hyW, hyC⟩ := Finset.mem_inter.1 hy
  refine Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨hC hxC, y, Finset.mem_inter.2 ⟨hyW, hC hyC⟩,
    rw3_sameRun_mono (rw3_img_mono hC) hr⟩, hxC⟩

/-- The 3′ cells are closed under whole runs of the clock's births. -/
theorem rw3_closed (N S : Finset (Fin L)) :
    ∀ x ∈ runsMeet N S, ∀ y ∈ N, sameRun (img N) ((x.val : ℕ) : ℤ) ((y.val : ℕ) : ℤ) →
      y ∈ runsMeet N S := by
  intro x hx y hy hxy
  obtain ⟨-, z, hz, hzr⟩ := Finset.mem_filter.1 hx
  exact Finset.mem_filter.2 ⟨hy, z, hz,
    QPBXEncFRec.sameRun_trans (QPBXEncFRec.sameRun_symm hxy) hzr⟩

section Physical
variable (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (cut : Note L → Bool)
local notation "W" => rootS (texShellAtC F γ ω L j i t)
local notation "N" => newCells F γ ω L
local notation "clk" => physicalClock F γ L ω j i t cut

/-- At a `conj` position, each side of the rotation ports costs at most the newborn root-window
run sites that lie in the cells of this position. -/
theorem rw3_side {τ : CLEx L} (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t))
    (hU : usubF (toL τ) = img W) (ch : Finset ℤ) (q : List ℕ) {T : Op L} {S : Finset (Fin L)}
    {z z' : Config L} {a : LEx L} (hq : atP (toL τ) q = some (.un (.conj T) S z z' a)) :
    QREBGuide.hullSum (ndS T) (ch ∩ mask T (cells3PR F γ L ω j i t cut τ q) (usubF (toL τ))
        (img S ∪ reachF (usubF (toL τ)) a)) ≤
      ∑ s ∈ range j, ∑ x ∈ runsMeet (N s) W,
        if clk q = some s ∧ x ∈ cells3PR F γ L ω j i t cut τ q then 1 else 0 := by
  obtain ⟨s, hsj, hclk, hV, -⟩ := rotation_at_position F γ L ω j i t cut hτ q hq
  have hcell : cells3PR F γ L ω j i t cut τ q =
      runsMeet (N s) (sites L (locAt (usubF (toL τ)) (toL τ) q)) := by
    simp [cells3PR, cells3P, hclk]
  have hsum : (∑ s' ∈ range j, ∑ x ∈ runsMeet (N s') W,
        if clk q = some s' ∧ x ∈ cells3PR F γ L ω j i t cut τ q then 1 else 0) =
      (runsMeet (N s) W ∩ cells3PR F γ L ω j i t cut τ q).card := by
    rw [Finset.sum_eq_single s]
    · simp only [hclk, true_and]
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]
      simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun x _ => ?_
      have : ¬ (clk q = some b) := by
        rw [hclk]
        intro h
        exact hb (Option.some.inj h).symm
      simp [this]
    · intro hb
      exact absurd (Finset.mem_range.2 hsj) hb
  rw [hsum]
  have hA : ndS T ⊆ img (N s) := by
    intro x hx
    exact QPBXEncFNest.ndS_Tall_run F γ ω L s (show x ∈ ndS (QPCodex.runRotation F γ ω L s) by
      rw [← hV]; exact hx)
  have hCsub : cells3PR F γ L ω j i t cut τ q ⊆ N s := by
    rw [hcell]
    intro x hx
    exact (Finset.mem_filter.1 hx).1
  have hmask : ch ∩ mask T (cells3PR F γ L ω j i t cut τ q) (usubF (toL τ))
      (img S ∪ reachF (usubF (toL τ)) a) ⊆ img (cells3PR F γ L ω j i t cut τ q) := by
    intro x hx
    have h1 := (Finset.mem_inter.1 hx).2
    have h2 : x ∈ keptSites (cells3PR F γ L ω j i t cut τ q) (img S ∪ reachF (usubF (toL τ)) a) :=
      (Finset.mem_inter.1 h1).2
    exact rw3_img_mono (Finset.filter_subset _ _) h2
  refine rw3_hull (N s) _ W hCsub ?_ hA ?_ hmask ?_
  · rw [hcell]
    exact rw3_closed _ _
  · intro x hx
    exact (Finset.mem_inter.1 (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).1).2
  · intro x hx
    have := (Finset.mem_inter.1 (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).1).1
    rwa [hU] at this

/-- **The rotation ports of every guide** cost at most twice the ply-weighted newborn run sites
meeting the root window. -/
theorem rw3_rotWin_le_ply {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t))
    (hU : usubF (toL τ) = img W) (g : Gd) :
    QREBGuide.rotWin (cells3PR F γ L ω j i t cut τ) (usubF (toL τ)) g (toL τ) [] ≤
      2 * ∑ s ∈ range j, ∑ x ∈ runsMeet (N s) W,
        plyCount clk (cells3PR F γ L ω j i t cut τ) (usubF (toL τ)) s x (toL τ) [] := by
  unfold QREBGuide.rotWin
  have h1 := QREBGuide.rotationCharge_le_at
    (fun p T R => QREBGuide.hullSum (ndS T) (g.chI p ∩
        mask T (cells3PR F γ L ω j i t cut τ p) (usubF (toL τ)) R) +
      QREBGuide.hullSum (ndS T) (g.chO p ∩ mask T (cells3PR F γ L ω j i t cut τ p) (usubF (toL τ)) R))
    (fun q _ _ => ∑ s ∈ range j, ∑ x ∈ runsMeet (N s) W, ∑ _b : Fin 2,
        if clk q = some s ∧ x ∈ cells3PR F γ L ω j i t cut τ q then 1 else 0)
    (usubF (toL τ)) (toL τ)
    (fun q T S z z' a hq => by
      have hI := rw3_side F γ L ω j i t cut hτ hU (g.chI q) q hq
      have hO := rw3_side F γ L ω j i t cut hτ hU (g.chO q) q hq
      show _ + _ ≤ _
      have : (∑ s ∈ range j, ∑ x ∈ runsMeet (N s) W, ∑ _b : Fin 2,
          if clk q = some s ∧ x ∈ cells3PR F γ L ω j i t cut τ q then 1 else 0) =
          2 * (∑ s ∈ range j, ∑ x ∈ runsMeet (N s) W,
          if clk q = some s ∧ x ∈ cells3PR F γ L ω j i t cut τ q then 1 else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [Finset.sum_const]
      rw [this]
      omega) (toL τ) [] (atP_nil _)
  refine h1.trans ?_
  have h3 : rotationCharge (fun q (_ : Op L) (_ : Finset ℤ) =>
      ∑ s ∈ range j, ∑ x ∈ runsMeet (N s) W, ∑ _b : Fin 2,
        if clk q = some s ∧ x ∈ cells3PR F γ L ω j i t cut τ q then 1 else 0)
      (usubF (toL τ)) (toL τ) [] =
      ∑ s ∈ range j, ∑ x ∈ runsMeet (N s) W, ∑ _b : Fin 2,
        plyCount clk (cells3PR F γ L ω j i t cut τ) (usubF (toL τ)) s x (toL τ) [] := by
    rw [rotationCharge_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [rotationCharge_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [rotationCharge_sum]
    rfl
  rw [h3, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun s _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Finset.sum_const]

end Physical

section Star
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) {γ : ℝ} {D : ℕ}

/-- **RW-3P**: the rotation-port window of every guide is at most `2 · 309 D n`. Needs `hγ`
(the frozen `RotWin3PLeStmt` leaves it implicit; it is needed for the tracked birth mass). -/
theorem rotWin3PLe (hγ : (F3g Crec P QUConst.qStar).InRange γ) : RotWin3PLeStmt Crec P γ D := by
  intro hply L ω j i t hf τ hτ g
  have hτ' := (List.mem_filter.mp hτ).1
  have hU := QPCodex.tracked_eq_rootWindow (QXFinal.legal_X P.densityBound hγ) hf.1 j i t _ hτ'
  have h1 := rw3_rotWin_le_ply (F3g Crec P QUConst.qStar) γ L ω j i t
    (YRuleC.cut (YRuleF3COg Crec (P := P) (q := QUConst.qStar) γ) L ω j i t) hτ' hU g
  have hb := QPCodex.tracked_birth_mass_F3g (Crec := Crec) hγ j i t hf
  have hb' : ∑ s ∈ range j, (runsMeet (newCells (F3g Crec P QUConst.qStar) γ ω L s)
      (rootS (texShellAtC (F3g Crec P QUConst.qStar) γ ω L j i t))).card ≤
      309 * grade (F3g Crec P QUConst.qStar) γ ω L j i := by exact_mod_cast hb
  refine h1.trans ?_
  have h2 : ∑ s ∈ range j, ∑ x ∈ runsMeet (newCells (F3g Crec P QUConst.qStar) γ ω L s)
      (rootS (texShellAtC (F3g Crec P QUConst.qStar) γ ω L j i t)),
      plyCount (physicalClock (F3g Crec P QUConst.qStar) γ L ω j i t
        (YRuleC.cut (YRuleF3COg Crec (P := P) (q := QUConst.qStar) γ) L ω j i t))
        (cells3PR (F3g Crec P QUConst.qStar) γ L ω j i t
          (YRuleC.cut (YRuleF3COg Crec (P := P) (q := QUConst.qStar) γ) L ω j i t) τ)
        (usubF (toL τ)) s x (toL τ) [] ≤
      D * ∑ s ∈ range j, (runsMeet (newCells (F3g Crec P QUConst.qStar) γ ω L s)
        (rootS (texShellAtC (F3g Crec P QUConst.qStar) γ ω L j i t))).card := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    calc _ ≤ ∑ _x ∈ runsMeet (newCells (F3g Crec P QUConst.qStar) γ ω L s)
            (rootS (texShellAtC (F3g Crec P QUConst.qStar) γ ω L j i t)), D :=
          Finset.sum_le_sum fun x _ => hply L ω j i t hf τ hτ s (Finset.mem_range.1 hs) x
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h3 := Nat.mul_le_mul_left D hb'
  have h4 : 2 * (309 * D) * grade (F3g Crec P QUConst.qStar) γ ω L j i =
      2 * (D * (309 * grade (F3g Crec P QUConst.qStar) γ ω L j i)) := by ring
  rw [h4]
  exact Nat.mul_le_mul_left 2 (h2.trans h3)

end Star

end QR3P
