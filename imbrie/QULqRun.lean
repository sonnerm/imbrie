import imbrie.QULiRun
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QULqRun · the window box of a formal state is read off its history's register (worker QULq)

Round of 2026-12-07 21:00, item 3, row `QULq`. Log: `QU_LQ_log.md`.

The formal run (`LR.fRun`, `I1JPass.opRunF`) sets the partition of the state at clock `k + 1` to
`RS.partOf L (fRegFrom … H (k + 1)).cells` (`I1RLReg.part_opRunF`, `rfl`): a function of the HISTORY alone (no
value, no sample, no mask). Here:

* `k_fRun`: the formal state at history clock `k` has PX clock `k + 1` (every sample, mask, history);
* **`pcoh_fRun`**: that partition is coherent with the register (`RS.PCoh`), given disjoint stored cells;
* **`boxP_fRun`**: so the window box of a record (`RT.boxP`, the input of `rq`) is the box of the
  register's collar `PP.preimage (fRegFrom … (k + 1)).cells` (`RT.boxP_eq_boxG`);
* **`formalU_cells`**: upstream's (U) (`I1Geom.formal_U`, packing (K1)) for the register of an admissible
  history, stated on `fRegFrom`'s cells;
* `book_ne_wit`: the records of the witness's formal states have nonempty bookings (QULe's `suppF_run`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULq

open MBL ImbrieModel PX PX.RS PX.RP PX.FH QPRun QPT1Price QPRLT1

variable {L : ℕ}

/-! ## 1. Clock and partition of the formal state -/

section Run
variable (P : Params) (D : RS.Diag L) (par : PP.RegParams) (n : Birth.Stage.Numerics) (μ : ℤ → Bool)
  (ω : Disorder) (o : ℤ) (plus : Config L) (H : FH.Hist)

/-- **The formal state at history clock `k` has PX clock `k + 1`.** -/
theorem k_fRun : ∀ k, (LR.fRun P D par n μ ω o plus H k).st.k = k + 1
  | 0 => rfl
  | k + 1 => by
    have ih := k_fRun k
    have hG : (I1JPass.gpassF P (LR.fRun P D par n μ ω o plus H k)).st.k = k + 1 := ih
    show (I1JPass.gpassF P (LR.fRun P D par n μ ω o plus H k)).st.k + 1 = k + 1 + 1
    rw [hG]

/-- **The partition of the formal state at clock `k + 1` is coherent with the register** of the history at
clock `k + 1` (the cells of the partition are `partOf` of its stored cells, flags `flagOf`). -/
theorem pcoh_fRun (k : ℕ)
    (hd : (fRegFrom (FPar.ofReg par).a CC.empty H (k + 1)).cells.Pairwise (fun c c' => ¬ c.Meets c')) :
    PCoh (LR.fRun P D par n μ ω o plus H (k + 1)).st (fRegFrom (FPar.ofReg par).a CC.empty H (k + 1)).toReg := by
  set cs := (fRegFrom (FPar.ofReg par).a CC.empty H (k + 1)).cells with hcs
  have hpart : (LR.fRun P D par n μ ω o plus H (k + 1)).st.part = RS.partOf L cs := rfl
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · rcases RS.partOf_cases L cs hd c with ⟨-, d, hd0, he⟩ | ⟨hf, -, -, -⟩
    · exact ⟨d, hd0, he⟩
    · have hf' : (LR.fRun P D par n μ ω o plus H (k + 1)).st.isPart c = false := hf
      rw [hf'] at hc
      exact absurd hc (by decide)
  · rcases RS.partOf_cases L cs hd c with ⟨hf, -, -, -⟩ | ⟨-, i, hi, hno⟩
    · have hf' : (LR.fRun P D par n μ ω o plus H (k + 1)).st.isPart c = true := hf
      rw [hf'] at hc
      exact absurd hc (by decide)
    · exact ⟨i, hi, hno⟩

/-- **The window box of a record of the formal state at clock `k + 1`** is the box of the register's
`12 a`-cell collar of its booking, padded by `reach + 1` (any base parameters `bp`, `Pb`). -/
theorem boxP_fRun (bp : BoxPar) (Pb : Params) (k : ℕ)
    (hd : (fRegFrom (FPar.ofReg par).a CC.empty H (k + 1)).cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (i : (LR.fRun P D par n μ ω o plus H (k + 1)).st.ord.idx) :
    RT.boxP bp Pb 0 L (LR.fRun P D par n μ ω o plus H (k + 1)).st.part
        ((LR.fRun P D par n μ ω o plus H (k + 1)).st.ord.entry i).book
        (LR.fRun P D par n μ ω o plus H (k + 1)).st.k =
      boxOf 0 L (PP.preimage (fRegFrom (FPar.ofReg par).a CC.empty H (k + 1)).cells
          (ivOf ((LR.fRun P D par n μ ω o plus H (k + 1)).st.part.phys
            ((LR.fRun P D par n μ ω o plus H (k + 1)).st.ord.entry i).book))
          (12 * Pb.a (LR.fRun P D par n μ ω o plus H (k + 1)).st.k))
        (reach bp Pb (LR.fRun P D par n μ ω o plus H (k + 1)).st.k + 1) :=
  RT.boxP_eq_boxG hd (pcoh_fRun P D par n μ ω o plus H k hd) i

end Run

/-! ## 2. (U) on the register of an admissible history -/

/-- **(U) for the formal register of an admissible history** (`I1Geom.formal_U`, upstream's `PP.A3_U`
through `I1Geom.wfReg`), on `fRegFrom`'s cells: a union of cells `J` has at most
`(4/3)(#cells(J) + G a_{t+1}/q_-)` sites. -/
theorem formalU_cells {par : PP.RegParams} {H : FH.Hist} (hH : I1Geom.Adm par H) (t : ℕ) (J : PP.Iv)
    (hJ : PP.UnionOfCells (fRegFrom (FPar.ofReg par).a CC.empty H t).cells J) :
    (J.len : ℝ) ≤ 4 / 3 * ((PP.qcount (fRegFrom (FPar.ofReg par).a CC.empty H t).cells J : ℝ) +
      par.G * par.a (t + 1) / par.qm) := by
  have hc : (I1Geom.fReg par H t).cells = (fRegFrom (FPar.ofReg par).a CC.empty H t).cells := by
    rw [I1Geom.fReg_eq_toReg]
    rfl
  have h := I1Geom.formal_U hH t J (by rw [hc]; exact hJ)
  rw [hc] at h
  exact h

/-! ## 3. Nonempty bookings on the witness's formal run -/

section Wit
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **The records of the witness's formal state have nonempty bookings**, every clock (QULe's support
invariant along `opRunF`: `SInv.ord`, a booking). -/
theorem book_ne_wit {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key} {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j) (k : ℕ) :
    ∀ i, ((QULi.fW F γ L ω μ H k).st.ord.entry i).book.Nonempty := by
  obtain ⟨hu, hA, hμ, -⟩ := hW
  obtain ⟨hY, hS, hP, -⟩ := QUDRSupp.hyp_pr hL hu
  have hμ' : SB.mask (F.n γ) ω = μ := hμ
  subst hμ'
  have h1 := (QULe.suppF_run hA hS hP (GF.startM_fstartY hY 0 L (F.plus L))
    (GF.startS_fstartY hY 0 L (F.plus L)) k).1
  exact fun i => (h1.s.ord i).2.1

end Wit

end QULq
