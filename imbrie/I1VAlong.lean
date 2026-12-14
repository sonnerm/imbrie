import imbrie.I1VFrame
import imbrie.I1WRun
import imbrie.I1OpStep

/-!
# I1VAlong: frame helpers along the completed formal run `𝔚`

* **`wRun_FBf`**: (F-b, free sites) along `𝔚` with no hypothesis on the history.
* `herm_diag_eq`: a Hermitian diagonal operator is the diagonal matrix of its real diagonal entries.
* `FA_of_gates_one`, `FBf_of_gates_one`: (F-a) and (F-b, free sites) when all gates are `1`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1VAlong

open MBL Matrix ImbrieModel PX PX.PW PX.RS I1OpStep I1WRun I1VFrame

variable {L : ℕ}

/-! ## Along the completed run `𝔚` -/

section Run
variable (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L) (F0 : PP.Reg)
  (H : I1Hist.Hist)

/-- The intermediate state of clock `j` (after the completed weak pass). -/
abbrev Zof (j : ℕ) : GState L := wPass W (wRun W D ω o Y0 F0 H j)

/-- The register after the step of clock `j`. -/
abbrev Rof (j : ℕ) : PP.Reg :=
  cc (commitBs (cfg W.par (wRun W D ω o Y0 F0 H j).Y.st.k) (wRun W D ω o Y0 F0 H j).F
    (I1OpRun.birthsAt H j))

theorem wRun_succ_Y (j : ℕ) : (wRun W D ω o Y0 F0 H (j + 1)).Y =
    (opStep W.P D (cfg W.par (wRun W D ω o Y0 F0 H j).Y.st.k) (Zof W D ω o Y0 F0 H j)
      (wRun W D ω o Y0 F0 H j).F (I1OpRun.birthsAt H j)).1 := rfl

theorem wRun_succ_F (j : ℕ) : (wRun W D ω o Y0 F0 H (j + 1)).F = Rof W D ω o Y0 F0 H j := rfl

/-- **(F-b), free sites, along `𝔚` (no hypothesis on the history)**: from a start whose gates commute
with `Z_i` off its cores, at every clock every gate commutes with `Z_i` at every site in no current
core. -/
theorem wRun_FBf (h0 : FBf Y0.st (cc F0)) : ∀ j, FBf (wRun W D ω o Y0 F0 H j).Y.st
    (wRun W D ω o Y0 F0 H j).F := by
  intro j
  induction j with
  | zero => exact h0
  | succ j ih =>
    rw [wRun_succ_Y, wRun_succ_F]
    exact FBf_opStep W.P D (Zof W D ω o Y0 F0 H j) (I1OpRun.birthsAt H j) _ _ ih

end Run

/-- A Hermitian diagonal operator is the diagonal matrix of its real diagonal entries. -/
theorem herm_diag_eq {d : Op L} (hd : d.IsDiag) (hh : star d = d) :
    d = diagonal fun s => (((d s s).re : ℝ) : ℂ) := by
  conv_lhs => rw [← hd.diagonal_diag]
  congr 1
  funext s
  have h := congrFun (congrFun hh s) s
  rw [star_apply] at h
  exact (Complex.conj_eq_iff_re.mp h).symm

/-! ## The starts -/

theorem FA_of_gates_one (X : PX.State L) (h : ∀ c, X.gate c = 1) : FA X := fun c => by
  rw [h c, OneMemClass.coe_one]
  exact IntervalAverage.supportedOn_one _

theorem FBf_of_gates_one (X : PX.State L) (F : PP.Reg) (h : ∀ c, X.gate c = 1) : FBf X F :=
  fun c _ _ => by
    rw [h c, OneMemClass.coe_one]
    exact Commute.one_left _

end I1VAlong
