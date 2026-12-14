import imbrie.QPLRRun
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QULjBvol · `bvol` at keys inside `Λ`: a guard that meets `Λ` comes from a `B` that meets `Λ`
(worker QULj)

Round of 2026-12-07 20:00, Item 3, row `QULj`. Log: `QU_LJ_log.md` §4.

**`guard_meets_vol` (no bad birth).** For every `AdmC` history of a completed run from a start at PX
clock `1` with the empty register, every birth whose guard `S` meets `Λ` has `B` meeting `Λ`.
Induction on the clock of a first bad birth `β` (`S ∩ Λ ≠ ∅ = B ∩ Λ`):
1. no atom is assigned to `B` (`clip L B = ∅`), so `S = snap(snap B)` (`guardIv_of_noAsg`), and a site
   `x ∈ S ∩ Λ` lies in a stored cell `c` meeting `B` (`cell_of_snap2`; cells pairwise disjoint, (K)
   of `FH.adm_fk`);
2. `c` is the guard of a current core `P` (K2), `K_P ⊆ c` and `|c| ≤ ⌊G t_P⌋ ≤ ⌊A t_P^p⌋` (K3, K5,
   `I1HistAdm.ofReg_sep`); `B` meets `c`, so `gap(B, K_P) < |c|`, and the closure of `β` ended
   (`FH.adm_far`): `K_P ⊆ B`;
3. `P` is the core `(B', a_{k'}, S')` of an earlier record `β'` (`FH.applyRecs_mem`): `B' ⊆ B` misses `Λ`
   and `S' = c ∋ x`, a bad birth of a smaller clock.

**`bvol_in`**: the clause `GateRestD.bvol` at keys whose residual box `Qiv e` lies in `Λ` (no box
hypothesis needed). **`qiv_in_of_prin`**: every row witness with a principal, at `0 < L`, has its key
inside `Λ` (`boxG` is clipped to `Λ`); **`bvol_prin`**: the clause at witnesses with a principal. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULj

open ImbrieModel PX PX.PW PX.RS PX.FC QPT1Price

variable {L : ℕ}

/-! ## 1. Snapping -/

theorem foldl_min_cases (l : List PP.Iv) (x : ℤ) :
    l.foldl (fun m c => min m c.lo) x = x ∨ ∃ c ∈ l, l.foldl (fun m c => min m c.lo) x = c.lo := by
  induction l generalizing x with
  | nil => exact Or.inl rfl
  | cons c l ih =>
    rcases ih (min x c.lo) with h | ⟨c', hc', h⟩
    · rw [List.foldl_cons, h]
      rcases le_total x c.lo with h1 | h1
      · exact Or.inl (min_eq_left h1)
      · exact Or.inr ⟨c, List.mem_cons_self, min_eq_right h1⟩
    · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', h⟩

theorem foldl_max_cases (l : List PP.Iv) (x : ℤ) :
    l.foldl (fun m c => max m c.hi) x = x ∨ ∃ c ∈ l, l.foldl (fun m c => max m c.hi) x = c.hi := by
  induction l generalizing x with
  | nil => exact Or.inl rfl
  | cons c l ih =>
    rcases ih (max x c.hi) with h | ⟨c', hc', h⟩
    · rw [List.foldl_cons, h]
      rcases le_total c.hi x with h1 | h1
      · exact Or.inl (max_eq_left h1)
      · exact Or.inr ⟨c, List.mem_cons_self, max_eq_right h1⟩
    · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', h⟩

/-- **A site of `snap cells I` lies in `I` or in a stored cell meeting `I`.** -/
theorem mem_snap {cells : List PP.Iv} {I : PP.Iv} {z : ℤ} (h1 : (PP.snap cells I).lo ≤ z)
    (h2 : z ≤ (PP.snap cells I).hi) :
    (I.lo ≤ z ∧ z ≤ I.hi) ∨ ∃ c ∈ cells, c.Meets I ∧ c.lo ≤ z ∧ z ≤ c.hi := by
  by_cases hl : z < I.lo
  · right
    have e : (PP.snap cells I).lo = PP.snapLo cells I := rfl
    rcases foldl_min_cases (cells.filter fun c => decide (c.Meets I)) I.lo with h | ⟨c, hc, h⟩
    · exfalso
      rw [e, PP.snapLo, h] at h1
      omega
    · rw [List.mem_filter, decide_eq_true_eq] at hc
      rw [e, PP.snapLo, h] at h1
      exact ⟨c, hc.1, hc.2, h1, by have := hc.2.2; omega⟩
  · by_cases hh : I.hi < z
    · right
      have e : (PP.snap cells I).hi = PP.snapHi cells I := rfl
      rcases foldl_max_cases (cells.filter fun c => decide (c.Meets I)) I.hi with h | ⟨c, hc, h⟩
      · exfalso
        rw [e, PP.snapHi, h] at h2
        omega
      · rw [List.mem_filter, decide_eq_true_eq] at hc
        rw [e, PP.snapHi, h] at h2
        exact ⟨c, hc.1, hc.2, by have := hc.2.1; omega, h2⟩
    · left
      omega

theorem meets_symm {I J : PP.Iv} (h : I.Meets J) : J.Meets I := ⟨h.2, h.1⟩

theorem meets_of_mem {I J : PP.Iv} {z : ℤ} (h1 : I.lo ≤ z ∧ z ≤ I.hi) (h2 : J.lo ≤ z ∧ z ≤ J.hi) :
    I.Meets J := ⟨by omega, by omega⟩

/-- Two different members of a pairwise list are related, for a symmetric relation. -/
theorem pairwise_ne {α : Type} {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l → a ≠ b → R a b
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | x :: l, h, a, b, ha, hb, hab => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 ha with h1 | h1 <;> rcases List.mem_cons.1 hb with h2 | h2
    · exact absurd (h1.trans h2.symm) hab
    · rw [h1]; exact h.1 b h2
    · rw [h2]; exact hR _ _ (h.1 a h1)
    · exact pairwise_ne hR h.2 h1 h2 hab

/-- **A site of `snap cells (snap cells B)` outside `B` lies in a stored cell meeting `B`**, when the
stored cells are pairwise disjoint. -/
theorem cell_of_snap2 {cells : List PP.Iv} (hd : cells.Pairwise fun c c' => ¬ c.Meets c') {B : PP.Iv}
    {z : ℤ} (h1 : (PP.snap cells (PP.snap cells B)).lo ≤ z) (h2 : z ≤ (PP.snap cells (PP.snap cells B)).hi)
    (hz : ¬ (B.lo ≤ z ∧ z ≤ B.hi)) : ∃ c ∈ cells, c.Meets B ∧ c.lo ≤ z ∧ z ≤ c.hi := by
  rcases mem_snap h1 h2 with h | ⟨c, hc, hm, hz1, hz2⟩
  · rcases mem_snap h.1 h.2 with h' | h'
    · exact absurd h' hz
    · exact h'
  · refine ⟨c, hc, ?_, hz1, hz2⟩
    -- a site `y` of `c ∩ snap B`
    have hcl := c.le
    have hsl := (PP.snap cells B).le
    have hm1 := hm.1
    have hm2 := hm.2
    obtain ⟨y, hy1, hy2, hyc⟩ : ∃ y, (PP.snap cells B).lo ≤ y ∧ y ≤ (PP.snap cells B).hi ∧
        (c.lo ≤ y ∧ y ≤ c.hi) := by
      rcases le_total c.lo (PP.snap cells B).lo with h3 | h3
      · exact ⟨(PP.snap cells B).lo, le_rfl, hsl, h3, hm2⟩
      · exact ⟨c.lo, h3, hm1, le_rfl, hcl⟩
    rcases mem_snap hy1 hy2 with hB | ⟨c', hc', hm', hy1', hy2'⟩
    · exact meets_of_mem hyc hB
    · by_cases hcc : c = c'
      · subst hcc
        exact hm'
      · exact absurd (meets_of_mem hyc ⟨hy1', hy2'⟩)
          (pairwise_ne (fun _ _ h h' => h (meets_symm h')) hd hc hc' hcc)

/-- **The guard of a `B` outside `Λ` is `snap (snap B)`** (no atom is assigned to it). -/
theorem guardIv_of_noAsg (Z : GState L) (R : PP.Reg) {B : PP.Iv} (hB : clip L B = ∅) :
    guardIv Z R B = PP.snap R.cells (PP.snap R.cells B) := by
  have hA : asgSites Z B = ∅ := by
    unfold asgSites
    have hf : (Finset.univ.filter fun j => AsgAtom Z B j ∧ ¬ (Z.st.atom j).IsTable) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun j _ hj => ?_
      have hj' := hj.1
      unfold AsgAtom at hj'
      split at hj'
      · rw [hB, Finset.inter_empty] at hj'
        exact Finset.not_nonempty_empty hj'
      · obtain ⟨c, -, hc⟩ := hj'
        rw [hB, Finset.inter_empty] at hc
        exact Finset.not_nonempty_empty hc
    rw [hf, Finset.biUnion_empty]
  unfold guardIv hullS
  rw [hA]
  simp only [Finset.not_nonempty_empty, ↓reduceIte]

/-! ## 2. The gap to a core inside a cell met by `B` -/

theorem gap_le_len {B P c : PP.Iv} (hm : B.Meets c) (hP : P.Sub c) : B.gap P ≤ c.len := by
  unfold PP.Iv.gap PP.Iv.len
  have := P.le
  have := c.le
  have h1 := hm.1
  have h2 := hm.2
  have h3 := hP.1
  have h4 := hP.2
  rcases le_total B.lo P.lo with a1 | a1 <;> rcases le_total B.hi P.hi with a2 | a2 <;>
    simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, a1, a2] <;> omega

/-! ## 3. No bad birth -/

section NBB
variable {par : I1FRun.Params} {W : I1WRun.WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {H : I1Hist.Hist}

/-- **No bad birth**: along an `AdmC` history of a completed run from a start at PX clock `1` with the
empty register, every birth whose guard meets `Λ` has its quantum interval meeting `Λ`. -/
theorem guard_meets_vol (hk : Y0.st.k = 1) (hA : GF.AdmC par W D ω o Y0 I1Geom.reg0 H) :
    ∀ β ∈ H, (clip L β.S).Nonempty → (clip L β.B).Nonempty := by
  have hs : H.Pairwise (fun β β' => β.k ≤ β'.k) := (GF.adm_of_admC hA).1.1
  have hfk := fun t => PX.FH.adm_fk _ _ _ H hA (I1HistAdm.ofReg_mono W.par) (I1HistAdm.ofReg_sep W.par) t
  have hfar := PX.FH.adm_far _ _ _ _ H hA
  suffices key : ∀ n, ∀ β ∈ H, β.k = n → (clip L β.S).Nonempty → (clip L β.B).Nonempty from
    fun β hβ => key β.k β hβ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro β hβ hkn hS
  by_contra hBn
  have hB : clip L β.B = ∅ := Finset.not_nonempty_iff_eq_empty.1 hBn
  obtain ⟨x, hx⟩ := hS
  rw [mem_clip] at hx
  -- the register at the birth's clock
  set x0 := PX.FH.fRegFrom (PX.FH.FPar.ofReg W.par).a PX.FH.CC.empty H β.k with hx0
  have hcells : (wRunC par W D ω o Y0 I1Geom.reg0 H β.k).F.cells = x0.cells :=
    congrArg PX.FH.CC.cells (QPLR.wRunC_cc par W D ω o Y0 I1Geom.reg0 H hk hs β.k)
  -- the guard of `β`
  have hg := (hA.recs β hβ).guard
  have hSe : β.S = PP.snap x0.cells (PP.snap x0.cells β.B) := by
    rw [hg]
    show guardIv _ _ β.B = _
    rw [guardIv_of_noAsg _ _ hB, hcells]
  have hd : x0.cells.Pairwise fun c c' => ¬ c.Meets c' := (hfk β.k).cells_disjoint
  have hxB : ¬ (β.B.lo ≤ (x.val : ℤ) ∧ (x.val : ℤ) ≤ β.B.hi) := by
    intro h
    have : x ∈ clip L β.B := by rw [mem_clip]; exact h
    rw [hB] at this
    exact Finset.notMem_empty _ this
  rw [hSe] at hx
  obtain ⟨c, hc, hcm, hxc1, hxc2⟩ := cell_of_snap2 hd hx.1 hx.2 hxB
  -- the core whose guard is `c`
  obtain ⟨P, hP, hPg, -, -⟩ := (hfk β.k).k2.2 c hc
  obtain ⟨hPc, hPlen⟩ := (hfk β.k).k3 P hP
  obtain ⟨j, -, hPt⟩ := (hfk β.k).k5 P hP
  have hsep := I1HistAdm.ofReg_sep W.par j
  have hgap : β.B.gap P.iv ≤ c.len := by
    rw [← hPg] at hcm ⊢
    exact gap_le_len (meets_symm hcm) hPc
  have hPB : P.iv.Sub β.B := by
    rcases hfar β hβ P hP with h | h
    · exact h
    · exfalso
      rw [hPt] at h hPlen
      rw [hPg] at hPlen
      omega
  -- the record of the core
  rcases (PX.FH.applyRecs_mem _ _ PX.FH.CC.empty).1 P hP with h | ⟨m, hm, hPm⟩
  · exact absurd h List.not_mem_nil
  · rw [PX.FH.Hist.before, List.mem_filter, decide_eq_true_eq] at hm
    have hmB : clip L m.B = ∅ := by
      have e : m.B = P.iv := by rw [hPm]
      refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
      rw [mem_clip, e] at hz
      have : z ∈ clip L β.B := by rw [mem_clip]; exact ⟨by have := hPB.1; omega, by have := hPB.2; omega⟩
      rw [hB] at this
      exact Finset.notMem_empty _ this
    have hmS : (clip L m.S).Nonempty := by
      have e : m.S = c := by rw [← hPg, hPm]
      exact ⟨x, by rw [mem_clip, e]; exact ⟨hxc1, hxc2⟩⟩
    have := ih m.k (hkn ▸ hm.2) m hm.1 rfl hmS
    rw [hmB] at this
    exact Finset.not_nonempty_empty this

end NBB

/-! ## 4. `bvol` at keys inside `Λ`, and at witnesses with a principal -/

section Bvol
variable {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **The clause `GateRestD.bvol` at keys whose residual box lies in `Λ`** (the box hypothesis is not
used). -/
theorem bvol_in : ∀ L e r ω H μ j, QPRLT1.RowWit F par' γ L e r ω H μ j →
    0 ≤ (Qiv e).lo → (Qiv e).hi < L →
    ∀ β ∈ (H.restrict (Qiv e)).before (j + 1),
      (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (β.k + 1) β.S).sites ⊆ QPT1Def.resBox e → (clip L β.B).Nonempty := by
  intro L e r ω H μ j hW h0 hL β hβ _
  have hβ' : β ∈ H ∧ β.S.Meets (Qiv e) := by
    have h1 := (List.mem_filter.1 hβ).1
    exact I1HistLoc.mem_restrict.1 h1
  refine guard_meets_vol (L := L) rfl hW.2.1 β hβ'.1 ?_
  have hm1 := hβ'.2.1
  have hm2 := hβ'.2.2
  have hle := (Qiv e).le
  have hSl := β.S.le
  obtain ⟨y, hy0, hyL, hy1, hy2⟩ : ∃ y : ℤ, 0 ≤ y ∧ y < L ∧ β.S.lo ≤ y ∧ y ≤ β.S.hi := by
    rcases le_total β.S.lo (Qiv e).lo with h3 | h3
    · exact ⟨(Qiv e).lo, h0, by omega, h3, hm2⟩
    · exact ⟨β.S.lo, by omega, by omega, le_rfl, hSl⟩
  refine ⟨⟨y.toNat, by omega⟩, ?_⟩
  rw [mem_clip]
  constructor <;> simp only [Int.toNat_of_nonneg hy0] <;> omega

end Bvol

end QULj
