import imbrie.I1YCnt
import imbrie.I1ZRoster

/-! # I1YCnt · the masses of the roster's families (stage Y-3, part 2)

Round `i1c`, worker Z2. Log `I1Y_log.md` §3. The mass of every constructor of the roster in terms of
the depth-`m` words of its seeds (`I1YCnt.lay`):
* a list's depth-`m` layer is the layer of the list as a family of seeds (`lm_layer_lin`);
* a rotation (`RFam.rotate`, coefficient `1/m!`): `Σ_m (1/m!) · lay m` (`fm_rotate`);
* the integral transport of a residual (`1/(m+1)!`): `Σ_m (1/(m+1)!) · lay m` (`fm_integral`);
* a word series: `Σ_k` of its lists (`fm_series`); the pending families of a list of origins
  (`pendFam`, `fm_pendFam`, `fm_lay_pendFam`); sums of families (`fm_lay_add`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical ENNReal

namespace I1YCnt

open I1ZRoster

variable {L : ℕ}

/-! ## The layer of a list is the layer of its members -/

theorem sum_map_flatMap {α β : Type*} (as : List α) (f : α → List β) (c : β → ℝ≥0∞) :
    ((as.flatMap f).map c).sum = (as.map fun a => ((f a).map c).sum).sum := by
  induction as with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, ih]

theorem sum_layer_succ (gs xs : List (RT L)) (m : ℕ) (c : RT L → ℝ≥0∞) :
    ((rLayer gs xs (m + 1)).map c).sum =
      ((rLayer gs xs m).map fun y => (gs.map fun g => ((rChildren g [y]).map c).sum).sum).sum := by
  show ((gs.flatMap fun g => rChildren g (rLayer gs xs m)).map c).sum = _
  rw [sum_map_flatMap]
  have h : ∀ g, ((rChildren g (rLayer gs xs m)).map c).sum =
      ((rLayer gs xs m).map fun y => ((rChildren g [y]).map c).sum).sum := by
    intro g
    unfold rChildren
    rw [sum_map_flatMap]
    congr 1
    apply List.map_congr_left
    intro y _
    simp [List.flatMap_cons]
  rw [show (gs.map fun g => ((rChildren g (rLayer gs xs m)).map c).sum) =
      (gs.map fun g => ((rLayer gs xs m).map fun y => ((rChildren g [y]).map c).sum).sum) from
    List.map_congr_left fun g _ => h g]
  exact list_sum_comm gs (rLayer gs xs m) (fun g y => ((rChildren g [y]).map c).sum)

theorem sum_layer (gs : List (RT L)) (m : ℕ) :
    ∀ (xs : List (RT L)) (c : RT L → ℝ≥0∞),
      ((rLayer gs xs m).map c).sum = (xs.map fun x => ((rLayer gs [x] m).map c).sum).sum := by
  induction m with
  | zero => intro xs c; simp [rLayer]
  | succ m ih =>
    intro xs c
    rw [sum_layer_succ, ih xs]
    congr 1
    apply List.map_congr_left
    intro x _
    rw [sum_layer_succ]

theorem lm_layer_lin (gs xs : List (RT L)) (m p : ℕ) (z : ℤ) :
    lm (rLayer gs xs m) p z = fm (lay gs (RFam.ofList xs) m) p z := by
  rw [fm_lay]
  show _ = ∑' i : Fin xs.length, lm (rLayer gs [xs.get i] m) p z
  unfold lm
  rw [sum_layer gs m xs (wz p z), tsum_fintype]
  simp only [List.get_eq_getElem]
  exact (Fin.sum_univ_fun_getElem xs (fun x => ((rLayer gs [x] m).map (wz p z)).sum)).symm

/-! ## Rotations, integrals, series -/

theorem fm_rotate (gs : List (RT L)) (F : RFam L) (p : ℕ) (z : ℤ) :
    fm (F.rotate gs) p z = ∑' m, ENNReal.ofReal (((m.factorial : ℚ)⁻¹ : ℚ) : ℝ) * fm (lay gs F m) p z := by
  unfold fm RFam.rotate
  rw [ENNReal.tsum_sigma']
  simp_rw [ENNReal.tsum_sigma']
  have h : ∀ (i : F.idx) (m : ℕ), ∑' k : Fin (rLayer gs [F.term i] m).length,
      wz p z (rScale ((m.factorial : ℚ)⁻¹) ((rLayer gs [F.term i] m).get k)) =
      ENNReal.ofReal (((m.factorial : ℚ)⁻¹ : ℚ) : ℝ) * lm (rLayer gs [F.term i] m) p z := by
    intro i m
    rw [tsum_fintype]
    simp only [wz_scale (by positivity : (0 : ℚ) ≤ (m.factorial : ℚ)⁻¹), List.get_eq_getElem]
    rw [← Finset.mul_sum]
    congr 1
    exact Fin.sum_univ_fun_getElem _ (wz p z)
  simp_rw [h]
  rw [ENNReal.tsum_comm]
  congr 1
  funext m
  rw [ENNReal.tsum_mul_left]
  congr 1
  exact (fm_lay gs F m p z).symm

theorem fm_integral (gs : List (RT L)) (x : RT L) (p : ℕ) (z : ℤ) :
    fm (RFam.integral gs x) p z =
      ∑' m, ENNReal.ofReal (((((m + 1).factorial : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) * lm (rLayer gs [x] m) p z := by
  unfold fm RFam.integral
  rw [ENNReal.tsum_sigma']
  congr 1
  funext m
  rw [tsum_fintype]
  simp only [wz_scale (by positivity : (0 : ℚ) ≤ ((((m + 1).factorial : ℕ) : ℚ))⁻¹),
    List.get_eq_getElem]
  rw [← Finset.mul_sum]
  congr 1
  exact Fin.sum_univ_fun_getElem _ (wz p z)

theorem fm_series (w : ℕ → List (RT L)) (p : ℕ) (z : ℤ) :
    fm (RFam.series w) p z = ∑' k, lm (w k) p z := by
  unfold fm RFam.series
  rw [ENNReal.tsum_sigma']
  congr 1
  funext k
  rw [tsum_fintype]
  simp only [List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem _ (wz p z)

theorem fm_lay_add (gs : List (RT L)) (F G : RFam L) (m p : ℕ) (z : ℤ) :
    fm (lay gs (F.add G) m) p z = fm (lay gs F m) p z + fm (lay gs G m) p z := by
  rw [fm_lay, fm_lay, fm_lay]
  exact Summable.tsum_sum ENNReal.summable ENNReal.summable

/-! ## The pending families of a list of origins -/

/-- All members of all families of a list of origins, as one family. -/
def pendFam (os : List (ROrig L)) : RFam L :=
  ⟨Σ r : Fin os.length, (os.get r).fam.idx, fun x => (os.get x.1).fam.term x.2⟩

theorem fm_pendFam (os : List (ROrig L)) (p : ℕ) (z : ℤ) :
    fm (pendFam os) p z = (os.map fun o => fm o.fam p z).sum := by
  unfold fm pendFam
  rw [ENNReal.tsum_sigma', tsum_fintype]
  simp only [List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem os (fun o => ∑' i, wz p z (o.fam.term i))

theorem fm_lay_pendFam (gs : List (RT L)) (os : List (ROrig L)) (m p : ℕ) (z : ℤ) :
    fm (lay gs (pendFam os) m) p z = (os.map fun o => fm (lay gs o.fam m) p z).sum := by
  rw [fm_lay]
  unfold pendFam
  rw [ENNReal.tsum_sigma', tsum_fintype]
  simp only [List.get_eq_getElem]
  rw [Fin.sum_univ_fun_getElem os (fun o => ∑' i, lm (rLayer gs [o.fam.term i] m) p z)]
  congr 1
  apply List.map_congr_left
  intro o _
  rw [fm_lay]

end I1YCnt
