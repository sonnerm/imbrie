import imbrie.QULqRun
import imbrie.QULqWalk
import imbrie.QULiZero
import imbrie.QULiSplit
import imbrie.QULkA
import imbrie.QULhMeta
import imbrie.QULiK
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPConstExGeom
import imbrie.QPConstExRule
import imbrie.QPConstExFam
import imbrie.QXFinal3

/-! # QULqWin · the windows `RqT1s` at QULk's final families are PROVED at `F3` (worker QULq)

Round of 2026-12-07 21:00, item 3, row `QULq`. Log: `QU_LQ_log.md`.

QULi reduced the windows of the two formal runs of a Type I row (`QULi.RqT1s`, clocks `1 ≤ k ≤ j`) to
`WinBoxT1`: the window box `RT.boxP` of a record booked in `Km k` is the same on both runs and lies in
`resBox e`. Here it is proved at QULk's final families (`QULk.KT/KmT r0 (pF c_p) (gk par) gdA`) at `F3`, for
`186 ≤ c_p ≤ 4000` (so for QULk's window `617 ≤ c_p ≤ 4000`), from the row witness alone:

* §1 `box_facts` (no run): two registers `cs`, `cs'` with pairwise disjoint cells and the same cells meeting
  `Qiv e`; a length bound of type (U) on `cs`; a nonempty set of sites `S` lying `D` deep in `resBox e`
  (Λ-relative); `4/3 (n + 1 + C) + rr ≤ D + 1`. Then the box of the `n`-cell collar of `S` padded by `rr` is
  the same for `cs` and `cs'` and lies in `resBox e`. `winBoxAt_of`: the same for two states whose partitions
  are coherent with `cs`, `cs'` (`RT.boxP_eq_boxG`).
* §2 at `F3`: the depth (`depth_F3`: the collar has `≤ (4/3)(12 a_{k+1} + 1 + 216 a_{k+1}/1.7) − 1 <
  186 a_{k+1}` sites per side, QULk's `dKm k` leaves `213 a_k + 2 + c_p a_{k+1}`), **`winBoxAt_F3`**,
  **`rqT1s_F3`** (`QULi.RqT1s`), `deep0_F3` (QULk's `Km 0` is `≥ 481` deep), **`winBoxT1_F3`**
  (`QULi.WinBoxT1`, every clock), **`rqT1_F3`** (`QULi.RqT1`, the input of `ivmid_fam`).
* §3 the consumers: **`t1RunsKLp_F3A`** (QULk's `T1RunsKLp` at the final families from `LocStepR` ALONE: the
  witness's clocks are QULk's `w_F3A`, the windows are `rqT1_F3`, the start values QULc's), the split form
  `t1RunsKLp_F3A_split` (`LocPassR` + `LocRestR`), and `Remaining3LQ` / **`qaStatement_of_remaining3LQ`**
  (QULk's `Remaining3LKAp` with the field `t1runs` replaced by the local step `loc`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULq

open ImbrieModel PX PX.PW PX.RS PX.RP PX.FH QPT1Def QPT1Price QPRLT1

variable {L : ℕ}

/-! ## 1. The window box from a register bound -/

/-- **The box of the collar of a deep set of sites**: same for two registers that agree on `Qiv e`, and
inside `resBox e`. -/
theorem box_facts {e : CD.Key} {cs cs' : List PP.Iv} (hd : cs.Pairwise (fun c c' => ¬ c.Meets c'))
    (hd' : cs'.Pairwise (fun c c' => ¬ c.Meets c'))
    (hQ : ∀ d : PP.Iv, d.Meets (Qiv e) → (d ∈ cs ↔ d ∈ cs')) {C : ℝ}
    (hU : ∀ J : PP.Iv, PP.UnionOfCells cs J → (J.len : ℝ) ≤ 4 / 3 * ((PP.qcount cs J : ℝ) + C))
    {D n rr : ℕ} (hrr : 1 ≤ rr) (hdepth : 4 / 3 * ((n : ℝ) + 1 + C) + (rr : ℝ) ≤ (D : ℝ) + 1)
    {S : Finset (Fin L)} (hS : S.Nonempty) (hSK : S ⊆ QULd.inner L (resBox e) D) :
    boxOf 0 L (PP.preimage cs' (ivOf S) n) rr = boxOf 0 L (PP.preimage cs (ivOf S) n) rr ∧
      CD.lo e + 1 ≤ (boxOf 0 L (PP.preimage cs (ivOf S) n) rr).lo ∧
      (boxOf 0 L (PP.preimage cs (ivOf S) n) rr).hi ≤ CD.hi e := by
  obtain ⟨z, hzS, hIlo⟩ : ∃ z ∈ S, (ivOf S).lo = ((z : ℕ) : ℤ) :=
    ⟨S.min' hS, Finset.min'_mem S hS, by unfold ivOf; simp only [hS, ↓reduceDIte]⟩
  obtain ⟨w, hwS, hIhi⟩ : ∃ w ∈ S, (ivOf S).hi = ((w : ℕ) : ℤ) :=
    ⟨S.max' hS, Finset.max'_mem S hS, by unfold ivOf; simp only [hS, ↓reduceDIte]⟩
  have hz := QULd.mem_inner.1 (hSK hzS)
  have hw := QULd.mem_inner.1 (hSK hwS)
  have hzR := QULd.inner_mem (hSK hzS)
  have hwR := QULd.inner_mem (hSK hwS)
  simp only [resBox, Finset.mem_Icc] at hzR hwR
  have hzL := z.2
  have hwL := w.2
  -- the two collars on the side of `cs`
  have hcl := collarL_len hd hU (ivOf S) n
  have hcr := collarR_len hd hU (ivOf S) n
  have hJlo := preimage_lo_le (cells := cs) (ivOf S) n
  have hJhi := le_preimage_hi (cells := cs) (ivOf S) n
  have hL1 : (ivOf S).lo - (PP.preimage cs (ivOf S) n).lo + (rr : ℤ) ≤ (D : ℤ) := by
    have h : ((((ivOf S).lo - (PP.preimage cs (ivOf S) n).lo + (rr : ℤ) : ℤ)) : ℝ) ≤ ((D : ℤ) : ℝ) := by
      push_cast at hcl ⊢
      linarith
    exact_mod_cast h
  have hR1 : (PP.preimage cs (ivOf S) n).hi - (ivOf S).hi + (rr : ℤ) ≤ (D : ℤ) := by
    have h : ((((PP.preimage cs (ivOf S) n).hi - (ivOf S).hi + (rr : ℤ) : ℤ)) : ℝ) ≤ ((D : ℤ) : ℝ) := by
      push_cast at hcr ⊢
      linarith
    exact_mod_cast h
  -- the depth of `S` in `resBox e`, relative to `Λ`
  have hA : CD.lo e + 1 ≤ ((z : ℕ) : ℤ) - D ∨ CD.lo e + 1 ≤ 0 := by
    by_cases hc : D ≤ (z : ℕ)
    · have hy := hz ⟨(z : ℕ) - D, by omega⟩ (by push_cast [Nat.cast_sub hc]; omega)
        (by push_cast [Nat.cast_sub hc]; omega)
      simp only [resBox, Finset.mem_Icc] at hy
      push_cast [Nat.cast_sub hc] at hy
      exact Or.inl hy.1
    · have hL0 : 0 < L := by omega
      have hy := hz ⟨0, hL0⟩ (by push_cast; omega) (by push_cast; omega)
      simp only [resBox, Finset.mem_Icc] at hy
      push_cast at hy
      exact Or.inr hy.1
  have hB : ((w : ℕ) : ℤ) + D ≤ CD.hi e ∨ (L : ℤ) - 1 ≤ CD.hi e := by
    by_cases hc : (w : ℕ) + D ≤ L - 1
    · have hy := hw ⟨(w : ℕ) + D, by omega⟩ (by push_cast; omega) (by push_cast; omega)
      simp only [resBox, Finset.mem_Icc] at hy
      push_cast at hy
      exact Or.inl hy.2
    · have hy := hw ⟨L - 1, by omega⟩ (by push_cast [Nat.cast_sub (show 1 ≤ L by omega)]; omega)
        (by push_cast [Nat.cast_sub (show 1 ≤ L by omega)]; omega)
      simp only [resBox, Finset.mem_Icc] at hy
      push_cast [Nat.cast_sub (show 1 ≤ L by omega)] at hy
      exact Or.inr hy.2
  -- the box of `cs` inside `resBox e`
  have hlo : CD.lo e + 1 ≤ (boxOf 0 L (PP.preimage cs (ivOf S) n) rr).lo := by
    rw [QPKeys.boxOf_lo]
    omega
  have hhi : (boxOf 0 L (PP.preimage cs (ivOf S) n) rr).hi ≤ CD.hi e := by
    rw [QPKeys.boxOf_hi]
    omega
  -- the same box for `cs'`
  have hQlo : (Qiv e).lo = min (CD.lo e + 1) (CD.hi e) := rfl
  have hQhi : (Qiv e).hi = CD.hi e := rfl
  have hIQ : (ivOf S).Sub (Qiv e) := by
    refine ⟨?_, ?_⟩
    · rw [hQlo]; omega
    · rw [hQhi]; omega
  obtain ⟨rl, rh⟩ := preimage_relQ hd' hQ hIQ n
  have h1 : (Qiv e).lo < (PP.preimage cs (ivOf S) n).lo ∨ (Qiv e).lo ≤ 0 := by
    rw [hQlo]; omega
  have h2 : (PP.preimage cs (ivOf S) n).hi < (Qiv e).hi ∨ (L : ℤ) - 1 ≤ (Qiv e).hi := by
    rw [hQhi]; omega
  exact ⟨(boxOf_eq_of_relQ (L := L) rr rl rh h1 h2).symm, hlo, hhi⟩

/-- **`WinBoxAt` from the registers**: two states whose partitions are coherent with registers `R`, `R'`
(pairwise disjoint cells, the same cells meeting `Qiv e`), a bound of type (U) on `R`, nonempty bookings,
and a value box `Km` lying `D` deep in `resBox e` with `4/3 (12 a + 1 + C) + reach + 1 ≤ D + 1` at the
state's clock. -/
theorem winBoxAt_of {F : QPRun.RuleFam} {γ : ℝ} {e : CD.Key} {Km K : Finset (Fin L)} {Y Y' : GState L}
    {R R' : PP.Reg} (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hd' : R'.cells.Pairwise (fun c c' => ¬ c.Meets c')) (hp : PCoh Y.st R) (hp' : PCoh Y'.st R')
    (hQ : ∀ d : PP.Iv, d.Meets (Qiv e) → (d ∈ R.cells ↔ d ∈ R'.cells)) {C : ℝ}
    (hU : ∀ J : PP.Iv, PP.UnionOfCells R.cells J →
      (J.len : ℝ) ≤ 4 / 3 * ((PP.qcount R.cells J : ℝ) + C))
    {D : ℕ} (hKm : Km ⊆ QULd.inner L (resBox e) D)
    (hdepth : 4 / 3 * (((12 * (F.P γ).a Y.st.k : ℕ) : ℝ) + 1 + C) +
      ((reach F.bp (F.P γ) Y.st.k + 1 : ℕ) : ℝ) ≤ (D : ℝ) + 1)
    (hne : ∀ i, (Y.st.ord.entry i).book.Nonempty) :
    QULi.WinBoxAt F γ e Km K Y Y' := by
  intro ei g hg
  have hS : (Y.st.part.phys (Y.st.ord.entry g.1).book).Nonempty := Y.st.part.phys_nonempty (hne g.1)
  obtain ⟨heq, hlo, hhi⟩ := box_facts (n := 12 * (F.P γ).a Y.st.k)
    (rr := reach F.bp (F.P γ) Y.st.k + 1) hd hd' hQ hU (by omega) hdepth hS (hg.trans hKm)
  have hbox := RT.boxP_eq_boxG (bp := F.bp) (P := F.P γ) (o := 0) hd hp g.1
  have hbox' := RT.boxP_eq_boxG (bp := F.bp) (P := F.P γ) (o := 0) hd' hp' (ei.eo g).1
  refine ⟨?_, ?_, ?_⟩
  · rw [hbox', hbox]
    show boxOf 0 L (PP.preimage R'.cells (ivOf (Y'.st.part.phys (Y'.st.ord.entry (ei.eo g).1).book))
        (12 * (F.P γ).a Y'.st.k)) (reach F.bp (F.P γ) Y'.st.k + 1) =
      boxOf 0 L (PP.preimage R.cells (ivOf (Y.st.part.phys (Y.st.ord.entry g.1).book))
        (12 * (F.P γ).a Y.st.k)) (reach F.bp (F.P γ) Y.st.k + 1)
    rw [ei.eo_book g, ei.k_eq]
    exact heq
  · rw [hbox]
    exact hlo
  · rw [hbox]
    exact hhi

/-! ## 2. At `F3`, QULk's final families -/

section F3
open QPConstEx QXFinal3

/-- **The depth at `F3`**: at history clock `k + 1` (PX clock `k + 2`) the collar bound of (U) plus the
padding fits into QULk's `dKm (k + 1)` as soon as `186 ≤ c_p` (`c_p ≤ 4000`, `r0 ≤ 481` for QULk's closed
form): `4/3 (12 a + 1 + 216 a / 1.7) + 12358 S_{k+1} + 1 ≤ 12358 S_k + 12571 a_{k+1} + 3 + c_p a + 1`,
`a = a_{k+2}`. -/
theorem depth_F3 (P : DisorderLaw) (q : Par) (γ : ℝ) {cp r0 : ℕ} (hcp : 186 ≤ cp) (hcp' : cp ≤ 4000)
    (hr0 : r0 ≤ 481) (k : ℕ) :
    4 / 3 * (((12 * ((F3 P q).P γ).a (k + 1 + 1) : ℕ) : ℝ) + 1 +
        (F3 P q).par.G * (F3 P q).par.a (k + 1 + 1) / (F3 P q).par.qm) +
      ((reach (F3 P q).bp ((F3 P q).P γ) (k + 1 + 1) + 1 : ℕ) : ℝ) ≤
    ((QULk.dKm r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA (k + 1) : ℕ) : ℝ) + 1 := by
  have e1 : ((F3 P q).P γ).a (k + 1 + 1) = aT (k + 2) := rfl
  have e2 : (F3 P q).par.G = 216 := rfl
  have e3 : (F3 P q).par.a (k + 1 + 1) = aT (k + 2) := rfl
  have e4 : (F3 P q).par.qm = 17 / 10 := rfl
  have e5 : reach (F3 P q).bp ((F3 P q).P γ) (k + 1 + 1) = 12358 * QULk.ST (k + 1) :=
    QULk.reach_F3 P.densityBound (epsOf γ) (k + 1)
  have e6 : QULk.dKm r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA (k + 1) =
      12358 * QULk.ST k + 12571 * aT (k + 1) + 3 + cp * aT (k + 2) := QULk.dKm_succ_A hcp' hr0 k
  rw [e1, e2, e3, e4, e5, e6, QULk.ST_succ]
  have hcpa : (186 : ℝ) * (aT (k + 2) : ℝ) ≤ (cp : ℝ) * (aT (k + 2) : ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcp) (Nat.cast_nonneg _)
  have ha1 : (0 : ℝ) ≤ (aT (k + 1) : ℝ) := Nat.cast_nonneg _
  have ha2 : (0 : ℝ) ≤ (aT (k + 2) : ℝ) := Nat.cast_nonneg _
  push_cast
  have e7 : (216 : ℝ) * (aT (k + 2) : ℝ) / (17 / 10) = 2160 / 17 * (aT (k + 2) : ℝ) := by ring
  rw [e7]
  linarith

/-- **The window boxes at history clock `k + 1 ≤ j` of a row witness, QULk's final families, `F3`.** -/
theorem winBoxAt_F3 (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 186 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (k : ℕ) (hk : k + 1 < j + 1) :
    QULi.WinBoxAt (F3 P q) γ e
      (QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA L e j (k + 1))
      (QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA L e j (k + 1))
      (LR.fRun ((F3 P q).Pr γ ω) ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) μ ω 0 ((F3 P q).plus L) H
        (k + 1))
      (LR.fRun ((F3 P q).Pr γ (QPLR.wL e ω)) ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) (maskL e r)
        (QPLR.wL e ω) 0 ((F3 P q).plus L) (decH r.1) (k + 1)) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hA := QUGSep.admG_wit hW
  have hd := QUGSep.cells_disjoint_adm hA (k + 1)
  have hd' := QULh.cells_loc hW (t := k + 1) (by omega)
  have hk1 := k_fRun ((F3 P q).Pr γ ω) ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) μ ω 0 ((F3 P q).plus L)
    H (k + 1)
  refine winBoxAt_of (R := (fRegFrom (FPar.ofReg (F3 P q).par).a CC.empty H (k + 1)).toReg)
    (R' := (fRegFrom (FPar.ofReg (F3 P q).par).a CC.empty (decH r.1) (k + 1)).toReg)
    hd hd' (pcoh_fRun _ _ _ _ _ _ _ _ _ k hd) (pcoh_fRun _ _ _ _ _ _ _ _ _ k hd')
    (QULi.cellsN (QULi.hist_wit hW) _ CC.empty (by omega)) (formalU_cells hA (k + 1))
    (D := QULk.dKm r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA (k + 1)) (fun _ hx => hx) ?_
    (book_ne_wit hL hW (k + 1))
  rw [hk1]
  exact depth_F3 P q γ hcp hcp' hr0 k

/-- **`QULi.RqT1s` at QULk's final families, `F3`** (the windows at the clocks `1 ≤ k ≤ j`), for
`186 ≤ c_p ≤ 4000`, `r0 ≤ 481`, every `par'`: no hypothesis beyond the row witness. -/
theorem rqT1s_F3 (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} (hγ : (F3 P q).InRange γ)
    {cp r0 : ℕ} (hcp : 186 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) :
    QULi.RqT1s (F3 P q) par' γ (QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA)
      (QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA) := by
  intro L e r ω H μ j hW _ k hk hk1
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact QULi.rqAt_of_winBox ω (winBoxAt_F3 P q hγ hcp hcp' hr0 hW k' hk)

/-- **QULk's `Km 0` is `481 = 12 a_1 + reach_1 + 1` deep** (`dKm 0 ≥ gdA 0 = 25161`). -/
theorem deep0_F3 (P : DisorderLaw) (q : Par) (γ : ℝ) (r0 cp : ℕ) :
    QULi.Deep0 (F3 P q) γ (QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA) := by
  intro L e j x hx y h1 h2
  have hd : 12 * ((F3 P q).P γ).a 1 + (reach (F3 P q).bp ((F3 P q).P γ) 1 + 1) ≤
      QULk.dKm r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA 0 := by
    have e : reach (bpT P.densityBound) (PT (epsOf γ)) 1 = 0 := by
      have := QULd.reach_bpT P.densityBound (epsOf γ) 0
      simpa using this
    have h25 : QULk.gdA 0 ≤ QULk.dKm r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA 0 :=
      (QULk.gd_le_dKg r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA 0).trans
        (QULk.dKg_le_dKm r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA 0)
    have h0 : QULk.gdA 0 = 25161 := rfl
    show 12 * (PT (epsOf γ)).a 1 + (reach (bpT P.densityBound) (PT (epsOf γ)) 1 + 1) ≤ _
    rw [e]
    show 12 * 40 + (0 + 1) ≤ _
    omega
  have hx' : x ∈ QULd.inner L (resBox e)
      (12 * ((F3 P q).P γ).a 1 + (reach (F3 P q).bp ((F3 P q).P γ) 1 + 1)) := QULd.inner_anti hd hx
  exact QULd.mem_inner.1 hx' y h1 h2

/-- **`QULi.WinBoxT1` at QULk's final families, `F3`** (every clock `k ≤ j`; clock `0` by QULi's
`winBoxAt_zero`). -/
theorem winBoxT1_F3 (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 186 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) :
    QULi.WinBoxT1 (F3 P q) par' γ (QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA)
      (QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA) := by
  intro L e r ω H μ j hW _ k hk
  rcases k with _ | k'
  · exact QULi.winBoxAt_zero (QULi.book_wit (QXFinal.legal_X P.densityBound hγ) hW)
      (deep0_F3 P q γ r0 cp L e j)
  · exact winBoxAt_F3 P q hγ hcp hcp' hr0 hW k' hk

/-- **`QULi.RqT1` at QULk's final families, `F3`** (every clock): the input `hrq` of `QULi.ivmid_fam`,
`t1RunsPos_F3_fam`, `ivmid_fam2`. -/
theorem rqT1_F3 (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} (hγ : (F3 P q).InRange γ)
    {cp r0 : ℕ} (hcp : 186 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) :
    QULi.RqT1 (F3 P q) par' γ (QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA)
      (QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA) :=
  QULi.rqT1_of_winBox (winBoxT1_F3 P q hγ hcp hcp' hr0)

/-! ## 3. The consumers -/

/-- **QULk's `T1RunsKLp` at the final families from the local step alone** (`617 ≤ c_p ≤ 4000`,
`r0 ≤ 481`): `iv` (every clock `≤ j + 1`), `mid` and the local clocks (every clock `< j + 1`) of every row
witness on positive volume. The witness's clocks are QULk's `w_F3A`, the windows `rqT1_F3`, the start values
QULc's (inside `QULi.ivmid_fam`). -/
theorem t1RunsKLp_F3A (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (hl : QULi.LocStepR (F3 P q) q.par1 γ (QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA)
      (QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA)) :
    QULk.T1RunsKLp (F3 P q) q.par1 γ (QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA)
      (QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hT := QULi.t1RunsPos_F3_fam P q hγ (QULi.famOK_QULk (F3 P q) r0 (QULd.pF cp) QULk.gdA)
    (fun L e r ω H μ j hW _ => QULk.w_F3A P q hcp hL r0 L e r ω H μ j hW) hl
    (rqT1_F3 P q hγ (by omega) hcp' hr0)
  exact ⟨hT.l, hT.iv, hT.mid⟩

/-- **The same with the local clock split** (`LocPassR` + `LocRestR`, QULh's LH3 / QULp's pass). -/
theorem t1RunsKLp_F3A_split (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (hlp : QULi.LocPassR (F3 P q) q.par1 γ (QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA)
      (QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA))
    (hlr : QULi.LocRestR (F3 P q) q.par1 γ (QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA)
      (QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA)) :
    QULk.T1RunsKLp (F3 P q) q.par1 γ (QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA)
      (QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hT := QULi.t1RunsPos_F3_split P q hγ (QULi.famOK_QULk (F3 P q) r0 (QULd.pF cp) QULk.gdA)
    (fun L e r ω H μ j hW _ => QULk.w_F3A P q hcp hL r0 L e r ω H μ j hW) hlp hlr
    (rqT1_F3 P q hγ (by omega) hcp' hr0)
  exact ⟨hT.l, hT.iv, hT.mid⟩

/-- **QULk's final structure with the Type I runs reduced to the local step**: `Remaining3LKAp` with the
field `t1runs` replaced by `loc` (`QULi.LocStepR` at the final families). -/
structure Remaining3LQ (P : DisorderLaw) (q : Par) (cp r0 D0 : ℕ) : Prop where
  hcp : 617 ≤ cp
  hcp' : cp ≤ 4000
  hr0 : r0 + D0 ≤ 481
  S_pos : 0 < q.S
  bx : ∀ γ, (F3 P q).InRange γ → QPBX.BXTheorem (T3 P q) (F3 P q) γ (cBX q)
  iso : ∀ γ, (F3 P q).InRange γ → QPCI.Reg.IsoHyp (F3 P q) γ
  meas : ∀ γ, (F3 P q).InRange γ → Meas'' (F3 P q) q.par1 γ
  dr : ∀ γ, (F3 P q).InRange γ → QPRLK.DRT1Hyp'' (F3 P q) q.par1 γ QXFinal2.K1
  loc : ∀ γ, (F3 P q).InRange γ → QULi.LocStepR (F3 P q) q.par1 γ
    (QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA)
    (QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA)
  prin : ∀ γ, (F3 P q).InRange γ → QULk.PrinRestKF3p (F3 P q) q.par1 γ cp D0
  gate : ∀ γ, (F3 P q).InRange γ → QULm.GateRestDp (F3 P q) q.par1 γ
  t2runs : ∀ γ, (F3 P q).InRange γ → QULd.T2RunsDR (T3 P q) (F3 P q) γ r0 (QULd.pF cp)
  row : ∀ γ, (F3 P q).InRange γ →
    QULd.RowRestD (T3 P q) (F3 P q) γ (QULd.pF cp) (QULd.KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par))
  test : ∀ γ, (F3 P q).InRange γ → QULd.TestRestD (T3 P q) (F3 P q) γ

theorem Remaining3LQ.toRemaining3LKAp {P : DisorderLaw} {q : Par} {cp r0 D0 : ℕ}
    (h : Remaining3LQ P q cp r0 D0) : QULk.Remaining3LKAp P q cp r0 D0 :=
  ⟨h.hcp, h.hcp', h.hr0, h.S_pos, h.bx, h.iso, h.meas, h.dr,
    fun γ hγ => t1RunsKLp_F3A P q hγ h.hcp h.hcp' (by have := h.hr0; omega) (h.loc γ hγ),
    h.prin, h.gate, h.t2runs, h.row, h.test⟩

/-- **`QAStatement P` from `Remaining3LQ`** (QULk's route at the final families; the Type I runs `l`,
`iv`, `mid` from the local step alone). -/
theorem qaStatement_of_remaining3LQ (P : DisorderLaw) {q : Par} {cp r0 D0 : ℕ}
    (h : Remaining3LQ P q cp r0 D0) : ImbrieModel.QAStatement P :=
  QULk.qaStatement_of_remaining3LKAp P h.toRemaining3LKAp

end F3

end QULq
