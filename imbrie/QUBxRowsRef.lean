import imbrie.QPBX
import imbrie.QPRLBox
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPT2Code

/-! # QUBxRowsRef · record components, birth boxes, and box-admissible pivots

Round QA against upstream (2026-12-07), package **QUBxRows** (ALLOCATION 16:15, goal 5).

Retains the record-projection lemmas (`recSt_hist`, `recSt_piv`, `recSt_mask`), the birth box `bbox`,
its identification with `QPRLT2.locBox` (`locBox_eq`), and the box-admissible pivot predicate `BoxOK`.
Unused goal-5 wrappers and refutations were archived to `imbrie_attic/_removed_decls/QUBxRowsRef.lean`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPT2Cat QPT2Cover QPT2Code

namespace QUBxRowsRef

/-! ## The record of a term -/

/-- The history of the record of a term is the actual local history. -/
theorem recSt_hist (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (τ : Term) :
    (QPBX.recSt F γ L ω j i τ).hist = locHist F γ L ω j (key F γ ω L j i) := by
  obtain ⟨s, hs, -, hh, -⟩ := run_prog F γ L ω j (key F γ ω L j i) τ
  rw [QPBX.recSt_eq hs, hh]

/-- The pivots of the record of a term are the births of the local history its rule flags. -/
theorem recSt_piv (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (τ : Term) :
    (QPBX.recSt F γ L ω j i τ).piv = (locHist F γ L ω j (key F γ ω L j i)).filter τ.piv := by
  obtain ⟨s, hs, -, -, hp⟩ := run_prog F γ L ω j (key F γ ω L j i) τ
  rw [QPBX.recSt_eq hs, hp]

/-- The mask of the record of a term is the actual hard mask on `Q`. -/
theorem recSt_mask (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (τ : Term) :
    (QPBX.recSt F γ L ω j i τ).mask = sitesOf (CD.lo (key F γ ω L j i) + 1)
      (maskBits (F.n γ).τ0 ω (CD.lo (key F γ ω L j i) + 1) (mQ (key F γ ω L j i))) := by
  obtain ⟨s, hs, hm, -, -⟩ := run_prog F γ L ω j (key F γ ω L j i) τ
  rw [QPBX.recSt_eq hs, hm]

/-! ## The box of a birth in the class's formal run -/

/-- **The birth box** of a birth with guard `S` recorded at formal step `k` (RS (X8)'s `Q_B` at PX
clock `k + 1`: `S` padded by `K_cmp a + h + C_inv a + 3`, clipped to `Λ`). -/
def bbox (F : RuleFam) (γ : ℝ) (L : ℕ) (k : ℕ) (S : PP.Iv) : Finset ℤ :=
  (I1WRun.boxS F.bp (F.P γ) 0 L (k + 1) S).sites

/-- **`locBox` is the birth box of the guard**: it depends on neither the class, nor `Q`, nor the
sample, nor `T` (the formal run's PX clock after `k` steps is `k + 1` for every history, and
`boxS` reads only the schedule `a`). -/
theorem locBox_eq (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (S Q : Finset ℤ) (c : T2Class)
    (ω : Disorder) (k : ℕ) (q : PP.Iv × PP.Iv × PP.Iv) :
    QPRLT2.locBox T F γ L S Q c ω k q = bbox F γ L k q.2.2 := by
  unfold QPRLT2.locBox bbox
  have hk : (FC.wPassC T.fp (wpar T F γ (ext S ω)) (frun T F γ L Q c (ext S ω) k)).st.k =
      k + 1 := by
    show (frun T F γ L Q c (ext S ω) k).Y.st.k = k + 1
    unfold frun FC.wRunPC
    rw [QPRLBox.clock_wRunC]
    have h1 : (FC.fstartY (wpar T F γ (ext S ω)).P (F.n γ) (maskFn Q c) (ext S ω) 0 L
      (F.plus L)).st.k = 1 := rfl
    omega
  rw [hk]
  rfl

/-- **A box-admissible pivot** at the key `e`: every birth of the actual local history at its clock
with its interval has its birth box inside `Q`. -/
def BoxOK (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (e : CD.Key) (b : PX.FH.BirthRec) :
    Prop :=
  ∀ q ∈ I1OpRun.birthsAt (locHist F γ L ω j e) b.k, q.2.1 = b.B → bbox F γ L b.k q.2.2 ⊆ Qu e

end QUBxRowsRef
