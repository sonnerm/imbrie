import imbrie.QUGSepHist

/-! # QUGSepCore · the cores of the two registers of a Type I row are pairwise disjoint (worker QUGSep)

Round QA against upstream; log `QU_GSEP_log.md`.

The input `hd` of `QULocShell.lg_wf` / `QULocPass.lg_local` / `QPLR.lg_of_wf` (pairwise disjoint cores of
the register of a completed run state, as `I1WPrim.coreUnits`) is proved here along **every** run
`wRunC` from the empty register whose history `l` is a clock-sorted `SepList` with `B ⊆ S` and whose
records are records of an `I1Geom.Adm` history `H`: the witness's run (`l = H`, where it is (G1),
`I1Geom.cores_disjoint`) and the local run of a row (`l = decH r.1`), whose history is NOT admissible.

The proof for the local run does not compare its cores with the witness's (`I1RLReg` determines only
the cores whose quantum interval meets `Q`). It uses that the quantum intervals of an admissible history
are **laminar** (`laminar`: an earlier `B` meeting a later `B'` lies in it; (A1) "`B` cuts no current
core", and every past `B` lies in a current core, `rec_covered`), and that a local core meeting a later
local `B'` is absorbed by it.

* `mem_cores_applyRecs`, `mem_cores_sorted`: the cores after a list of commits (clock form);
* `rec_covered`, `laminar`;
* `cores_pairwise_sub`: the register of a sorted `SepList` with `B ⊆ S` inside an admissible history has
  pairwise disjoint cores at every clock;
* **`coreUnits_disjoint`**: the hypothesis `hd` of `lg_wf` at every clock of `wRunC` along such a list. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUGSep

open ImbrieModel PX PX.PW PX.FH PX.RS

variable {L : ℕ}

theorem sub_trans' {I J K : PP.Iv} (h1 : I.Sub J) (h2 : J.Sub K) : I.Sub K :=
  ⟨h2.1.trans h1.1, h1.2.trans h2.2⟩

/-! ## 1. The cores after a list of commits -/

theorem mem_cores_applyRecs (a : ℕ → ℕ) (P : PP.Core) : ∀ (l : Hist) (x : CC),
    P ∈ (applyRecs a x l).cores ↔
      (P ∈ x.cores ∧ ∀ r ∈ l, ¬ P.iv.Sub r.B) ∨
        ∃ (l1 : Hist) (r : BirthRec) (l2 : Hist),
          l = l1 ++ r :: l2 ∧ P = ⟨r.B, a r.k, r.S⟩ ∧ ∀ r' ∈ l2, ¬ P.iv.Sub r'.B
  | [], x => by
    constructor
    · intro h
      exact Or.inl ⟨h, fun r hr => absurd hr (by simp)⟩
    · rintro (⟨h, -⟩ | ⟨l1, r, l2, he, -, -⟩)
      · exact h
      · exact absurd he.symm (by simp)
  | r :: l, x => by
    have e : applyRecs a x (r :: l) = applyRecs a (commitCC (a r.k) x r.B r.S) l := rfl
    rw [e, mem_cores_applyRecs a P l, I1RLReg.mem_commit_cores]
    constructor
    · rintro (⟨(⟨hx, hns⟩ | hPr), hl⟩ | ⟨l1, r0, l2, rfl, h0, h2⟩)
      · refine Or.inl ⟨hx, fun r' hr' => ?_⟩
        rcases List.mem_cons.1 hr' with rfl | h
        · exact hns
        · exact hl r' h
      · exact Or.inr ⟨[], r, l, rfl, hPr, hl⟩
      · exact Or.inr ⟨r :: l1, r0, l2, rfl, h0, h2⟩
    · rintro (⟨hx, hall⟩ | ⟨l1, r0, l2, he, h0, h2⟩)
      · exact Or.inl ⟨Or.inl ⟨hx, hall r List.mem_cons_self⟩,
          fun r' hr' => hall r' (List.mem_cons_of_mem _ hr')⟩
      · rcases l1 with _ | ⟨r1, l1⟩
        · simp only [List.nil_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact Or.inl ⟨Or.inr h0, h2⟩
        · simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact Or.inr ⟨l1, r0, l2, rfl, h0, h2⟩

/-- **The clock form of the cores**, for a clock-sorted `SepList` with `B ⊆ S` from the empty register:
a core is the core `(B, a_k, S)` of a record after which no record of a later clock has a quantum
interval containing `B`. -/
theorem mem_cores_sorted (a : ℕ → ℕ) {l : Hist} (hs : l.Pairwise (fun β β' => β.k ≤ β'.k))
    (hl : SepList l) (hBS : ∀ β ∈ l, β.B.Sub β.S) (P : PP.Core) :
    P ∈ (applyRecs a CC.empty l).cores ↔
      ∃ r ∈ l, P = ⟨r.B, a r.k, r.S⟩ ∧ ∀ r' ∈ l, r.k < r'.k → ¬ r.B.Sub r'.B := by
  rw [mem_cores_applyRecs]
  constructor
  · rintro (⟨h, -⟩ | ⟨l1, r, l2, rfl, h0, h2⟩)
    · exact absurd h (by simp [CC.empty])
    · refine ⟨r, List.mem_append_right _ List.mem_cons_self, h0, fun r' hr' hlt => ?_⟩
      have hP : P.iv = r.B := by rw [h0]
      rcases List.mem_append.1 hr' with h1 | h1
      · have := (List.pairwise_append.1 hs).2.2 r' h1 r List.mem_cons_self
        omega
      · rcases List.mem_cons.1 h1 with rfl | h1
        · exact absurd hlt (lt_irrefl _)
        · rw [← hP]
          exact h2 r' h1
  · rintro ⟨r, hr, h0, h2⟩
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hr
    refine Or.inr ⟨l1, r, l2, rfl, h0, fun r' hr' => ?_⟩
    have hP : P.iv = r.B := by rw [h0]
    rw [hP]
    have hle : r.k ≤ r'.k := (List.pairwise_cons.1 (List.pairwise_append.1 hs).2.1).1 r' hr'
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact h2 r' (List.mem_append_right _ (List.mem_cons_of_mem _ hr')) hlt
    · intro hsub
      have hne : r ≠ r' := by
        rintro rfl
        have hn := hl.nodup
        rw [List.nodup_append] at hn
        exact (List.nodup_cons.1 hn.2.1).1 hr'
      have hm1 := List.mem_append_right l1 (List.mem_cons_self (a := r) (l := l2))
      have hm2 := List.mem_append_right l1 (List.mem_cons_of_mem r hr')
      refine hl.apart r hm1 r' hm2 hne heq ?_
      have h1 := hBS r hm1
      have h2 := hBS r' hm2
      have := r.B.le
      exact ⟨by have := hsub.2; have := h2.2; have := h1.1; omega,
        by have := hsub.1; have := h2.1; have := h1.2; omega⟩

/-- The cores of a register built from the empty register have no repetition. -/
theorem cores_nodup (a : ℕ → ℕ) : ∀ (l : Hist) (x : CC), x.cores.Nodup → (applyRecs a x l).cores.Nodup
  | [], _, h => h
  | r :: l, x, h => cores_nodup a l (commitCC (a r.k) x r.B r.S) (by
      show (x.cores.filter (fun P : PP.Core => !decide (P.iv.Sub r.B)) ++
        [(⟨r.B, a r.k, r.S⟩ : PP.Core)]).Nodup
      rw [List.nodup_append]
      refine ⟨h.filter _, List.nodup_singleton _, fun P hP P' hP' => ?_⟩
      rw [List.mem_singleton] at hP'
      subst hP'
      rintro rfl
      have := (List.mem_filter.1 hP).2
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at this
      exact this ⟨le_refl _, le_refl _⟩)

/-! ## 2. Laminarity of the quantum intervals of an admissible history -/

/-- A quantum interval contained in a core stays contained in a core. -/
theorem covered (a : ℕ → ℕ) {I : PP.Iv} : ∀ (l : Hist) (x : CC), (∃ Q ∈ x.cores, I.Sub Q.iv) →
    ∃ Q ∈ (applyRecs a x l).cores, I.Sub Q.iv
  | [], _, h => h
  | r :: l, x, ⟨Q, hQ, hI⟩ => covered a l (commitCC (a r.k) x r.B r.S) (by
      by_cases h : Q.iv.Sub r.B
      · exact ⟨⟨r.B, a r.k, r.S⟩, I1RLReg.mem_commit_cores.2 (Or.inr rfl), sub_trans' hI h⟩
      · exact ⟨Q, I1RLReg.mem_commit_cores.2 (Or.inl ⟨hQ, h⟩), hI⟩)

/-- **Every committed quantum interval lies in a core of the register after the commits.** -/
theorem rec_covered (a : ℕ → ℕ) : ∀ (l : Hist) (x : CC) (r : BirthRec), r ∈ l →
    ∃ Q ∈ (applyRecs a x l).cores, r.B.Sub Q.iv
  | [], _, _, h => absurd h (by simp)
  | r0 :: l, x, r, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact covered a l _ ⟨⟨r.B, a r.k, r.S⟩, I1RLReg.mem_commit_cores.2 (Or.inr rfl),
        ⟨le_refl _, le_refl _⟩⟩
    · exact rec_covered a l _ r h

theorem cores_fReg (par : PP.RegParams) (H : Hist) (t : ℕ) :
    (I1Geom.fReg par H t).cores = (fRegFrom (FPar.ofReg par).a CC.empty H t).cores := by
  have e := I1Geom.fReg_eq_FH par H t
  show _ = (FH.fReg (FPar.ofReg par).a H t).cores
  rw [← e]
  rfl

/-- **The quantum intervals of an admissible history are laminar**: an earlier `B` meeting a later
`B'` lies in it ((A1) at the clock of `B'`: `B'` is a union of units, and `B` lies in a current core). -/
theorem laminar {par : PP.RegParams} {H : Hist} (hH : I1Geom.Adm par H) {β β' : BirthRec}
    (hβ : β ∈ H) (hβ' : β' ∈ H) (hk : β.k < β'.k) (hm : β.B.Meets β'.B) : β.B.Sub β'.B := by
  obtain ⟨Q, hQ, hsub⟩ := rec_covered (FPar.ofReg par).a (H.before β'.k) CC.empty β
    (List.mem_filter.2 ⟨hβ, by simpa using hk⟩)
  have hQ' : Q ∈ (I1Geom.fReg par H β'.k).cores := by
    rw [cores_fReg]
    exact hQ
  have hnc : (I1Geom.fReg par H β'.k).NoCut β'.B :=
    (PP.A2_noCut_iff_unionOfUnits _ β'.B).mpr (I1Geom.unionOfUnits hH hβ')
  exact sub_trans' hsub (hnc Q hQ' (I1Geom.meets_of_sub_of_meets hsub hm))

/-! ## 3. Disjoint cores along the run -/

/-- **The register of a sorted `SepList` with `B ⊆ S` whose records are records of an admissible
history has pairwise disjoint cores**, at every clock. No admissibility of `l` itself. -/
theorem cores_pairwise_sub {par : PP.RegParams} {H l : Hist} (hA : I1Geom.Adm par H)
    (hs : l.Pairwise (fun β β' => β.k ≤ β'.k)) (hl : SepList l) (hBS : ∀ β ∈ l, β.B.Sub β.S)
    (hsub : ∀ β ∈ l, β ∈ H) (t : ℕ) :
    (fRegFrom (FPar.ofReg par).a CC.empty l t).cores.Pairwise (fun P P' => ¬ P.iv.Meets P'.iv) := by
  set a := (FPar.ofReg par).a
  have hs' := hs.filter (fun r => decide (r.k < t))
  have hl' := hl.filter (fun r => decide (r.k < t))
  have hBS' : ∀ β ∈ l.filter (fun r => decide (r.k < t)), β.B.Sub β.S :=
    fun β hβ => hBS β (List.mem_of_mem_filter hβ)
  refine (cores_nodup a _ CC.empty (by simp [CC.empty])).pairwise_of_forall_ne fun P hP P' hP' hne => ?_
  have hP1 := (mem_cores_sorted a hs' hl' hBS' P).1 hP
  have hP2 := (mem_cores_sorted a hs' hl' hBS' P').1 hP'
  obtain ⟨r, hr, rfl, h2⟩ := hP1
  obtain ⟨r', hr', rfl, h2'⟩ := hP2
  have hrr : r ≠ r' := by
    rintro rfl
    exact hne rfl
  have hrl := List.mem_of_mem_filter hr
  have hrl' := List.mem_of_mem_filter hr'
  show ¬ r.B.Meets r'.B
  intro hm
  rcases lt_trichotomy r.k r'.k with hlt | heq | hgt
  · exact h2 r' hr' hlt (laminar hA (hsub r hrl) (hsub r' hrl') hlt hm)
  · refine hl.apart r hrl r' hrl' hrr heq ?_
    have h1 := hBS r hrl
    have h1' := hBS r' hrl'
    exact ⟨by have := hm.1; have := h1.1; have := h1'.2; omega,
      by have := hm.2; have := h1.2; have := h1'.1; omega⟩
  · exact h2' r hr hgt (laminar hA (hsub r' hrl') (hsub r hrl) hgt ⟨hm.2, hm.1⟩)

/-- **The hypothesis `hd` of `QULocShell.lg_wf`** (pairwise disjoint cores, as `I1WPrim.coreUnits`) at
every clock of a completed run from the empty register along a sorted `SepList` with `B ⊆ S` whose
records are records of an `I1Geom.Adm` history (any start at PX clock `1`, any gates). -/
theorem coreUnits_disjoint {cpar : I1FRun.Params} {W : I1WRun.WPar} {D : Diag L} {ω : Disorder} {o : ℤ}
    {Y0 : GState L} {H l : Hist} (hk : Y0.st.k = 1) (hA : I1Geom.Adm W.par H)
    (hs : l.Pairwise (fun β β' => β.k ≤ β'.k)) (hl : SepList l) (hBS : ∀ β ∈ l, β.B.Sub β.S)
    (hsub : ∀ β ∈ l, β ∈ H) (k : ℕ) :
    (I1WPrim.coreUnits (L := L) (FC.wRunC cpar W D ω o Y0 I1Geom.reg0 l k).F
      (FC.wRunC cpar W D ω o Y0 I1Geom.reg0 l k).gt).Pairwise (fun c c' => Disjoint c.1 c'.1) := by
  have hF := (GF.kF_wRunC (par := cpar) (W := W) (D := D) (ω := ω) (o := o) (Y0 := Y0)
    (F0 := I1Geom.reg0) (H := l) hk rfl hs k).2
  unfold I1WPrim.coreUnits
  rw [hF, List.pairwise_map, cores_fReg]
  exact (cores_pairwise_sub hA hs hl hBS hsub k).imp fun h => disjoint_clip h

end QUGSep
