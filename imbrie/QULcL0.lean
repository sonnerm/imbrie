import imbrie.QULcH0
import imbrie.QXFinal3
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QULcL0 · refutation: the clock-0 clause of `T1Runs.iv` fails at `L = 0`

Round of 2026-12-07 19:00, worker QULc. Log: `QU_LC_log.md` §3.

**Mechanism.** At `L = 0` the start `FC.fstartY` has one bare atom, the boundary bond `J_{−1}`
(`inl (inr 0)`), whose support is EMPTY (`bareSites` in `Fin 0`); it lies in every box, so
`LocEq K` between two starts forces `J_{−1}(ω) = J_{−1}(ω')` (`QULcH0.not_locEq_L0`). The Type I
local sample `wL e ω` sets `J_{−1} = 0` when `−1 ∉ box e`.

**Witness (`rowWit_L0`, explicit).** `L = 0`, empty history, the unit sample `ωL0` (all fields and
transverse fields `0`, `J_{−1} = 1/2`, other bonds `0`), its own mask, the key `eL0 = (a_{j+1}, 0, 0)`
(`box = {0}`, so `−1 ∉ box`), and the row key read off: `RowWit F par' γ 0 eL0 rL0 ωL0 [] μ j` for
EVERY rule family, `par'`, `γ`, `j`.

**Consequences (Lean).** The `iv` clause fails at `L = 0`, `k = 0` (`iv_false`), `(F3 P q).γb > 0`
as soon as `q.S > 0` (`F3_γb_pos`, `inRange_half`), and at `L = 0` no state has an ordinary record
(`ord_empty_L0`), so quantifying `iv`/`mid` over `L ≥ 1` loses nothing. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULcL0

open MBL ImbrieModel PX PX.PW QPRun QPT1Price QPRLT1 QULcH0

/-- The sample of the witness: fields and transverse fields `0`, `J_{−1} = 1/2`, other bonds `0`. -/
def ωL0 : Disorder := (fun _ => 0, fun _ => 0, fun x => if x = -1 then 1 / 2 else 0)

/-- The key of the witness: scale `a_{j+1}`, box `{0}`. -/
def eL0 (F : RuleFam) (γ : ℝ) (j : ℕ) : CD.Key := ((F.P γ).a (j + 1), 0, 0)

/-- The row key of the witness, read off the empty history and the sample's mask. -/
def rL0 (F : RuleFam) (γ : ℝ) (j : ℕ) : RowKey :=
  (QPT1PriceCount.locKey (Qiv (eL0 F γ j)) (j + 1) [], maskQ (eL0 F γ j) (PX.SB.mask (F.n γ) ωL0), ∅, ∅)

/-- **A row witness at `L = 0`**, for every rule family, `par'`, `γ`, `j`. -/
theorem rowWit_L0 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (j : ℕ) :
    RowWit F par' γ 0 (eL0 F γ j) (rL0 F γ j) ωL0 [] (PX.SB.mask (F.n γ) ωL0) j := by
  refine ⟨⟨fun z => ?_, fun x => ?_, fun x => ?_⟩, ⟨List.Pairwise.nil, fun r hr => absurd hr
    List.not_mem_nil, List.Pairwise.nil⟩, rfl, fun k q hq => ?_, rfl, rfl, rfl⟩
  · simp [ωL0, transverse]
  · simp [ωL0, field]
  · simp only [ωL0, bond]
    split_ifs <;> norm_num
  · simp [I1OpRun.birthsAt] at hq

theorem bond_ωL0 : bond ωL0 (-1) = 1 / 2 := by simp [ωL0, bond]

theorem neg_one_not_box (F : RuleFam) (γ : ℝ) (j : ℕ) : (-1 : ℤ) ∉ CD.box (eL0 F γ j) := by
  simp [CD.box, eL0, CD.lo, CD.hi]

theorem bond_ne (F : RuleFam) (γ : ℝ) (j : ℕ) :
    bond ωL0 (-1) ≠ bond (QPLR.wL (eL0 F γ j) ωL0) (-1) := by
  rw [bond_ωL0, bond_wL_out _ (neg_one_not_box F γ j)]
  norm_num

/-- **The clause `iv` of every `T1Runs` variant is false** (its instance at the witness, `k = 0`). -/
theorem iv_false (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) :
    ¬ (∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k ≤ j + 1,
      QLRun.LocEq (K L e j k) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k)
        (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0
          (F.plus L) (decH r.1) k)) := by
  intro h
  have := h 0 (eL0 F γ 0) (rL0 F γ 0) ωL0 [] _ 0 (rowWit_L0 F par' γ 0) 0 (Nat.zero_le _)
  exact not_locEq_L0 _ _ _ _ _ _ 0 _ _ _ (by simpa using bond_ne F γ 0) this

/-- `(F3 P q).γb > 0` when `q.S > 0`. -/
theorem F3_γb_pos (P : DisorderLaw) (q : QXFinal3.Par) (hS : 0 < q.S) : 0 < (QXFinal3.F3 P q).γb :=
  QPConstEx.FTc_γb_pos _ (lt_min (QPConstEx.e26_pos _) (QXFinal3.εX3_pos P q hS))

theorem inRange_half (P : DisorderLaw) (q : QXFinal3.Par) (hS : 0 < q.S) :
    (QXFinal3.F3 P q).InRange ((QXFinal3.F3 P q).γb / 2) := by
  have h := F3_γb_pos P q hS
  refine ⟨?_, ?_⟩ <;> rw [abs_of_pos (by positivity)] <;> linarith

/-! ## The repair loses nothing -/

/-- **At `L = 0` no state has an ordinary record** (anchors live in `Fin 0`): there is no principal,
so the consumers of `iv` (`prin`, `gate`) never read the clause at `L = 0`; quantifying `iv`, `mid`
over `0 < L` loses nothing. -/
theorem ord_empty_L0 (X : State 0) : IsEmpty X.ord.idx :=
  ⟨fun i => (X.ord.entry i).anchor.elim0⟩

end QULcL0
