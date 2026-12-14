import imbrie.QRS5O

/-! # QRS5OW4 · W4c: `hg` of the own provider on the boxes `KzO ovRec`

Item W4c of `QRS5O_workorder.md`. Prefix `w4_` for helpers.

* **Register link** (`w4_link`): every core of `(runR … k).F` is the core `B` of a birth `q` of a history
  clock `j < k`, and its stored gate is `birthGate` at the completed pass state of clock `j` of the SAME
  provider run (`I1WAgree.mem_cores_commitBs`, `setGates_of_mem`, `setGates_of_not_mem`; generic in the
  provider and the table modes).
* **`hgOwnR`**: `QRS5O.HgOwnStmtR` for every family: a core meeting the closure of an in-zone record sits in
  the guard of a birth that meets `KzO ovRec k`, hence is tested (`tested_of_meets_KzO`), hence has gate one
  (`gapOK_of_tested`, `birthGate_one`; shape of `QULpGate.gate_one_loc`). `hgOwnR_F3g`. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open ImbrieModel PX PX.PW PX.RS

namespace QRS5O

open I1OpStep I1OpRun I1WRun QUO2aRun QPRun QPT1Def QPT1Price QPRLT1
open QUGCbStmt

variable {L : ℕ}

section W4
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}

/-- `I1WAgree.setGates_of_mem`, with the key equation: the stored gate of a key that is the `B` of some birth
is the gate of a birth with that `B`. -/
theorem w4_setGates_of_mem (W : WPar) (ω : Disorder) (o : ℤ) (Z : GState L) :
    ∀ (bs : List (PP.Iv × PP.Iv × PP.Iv)) (gt : PP.Iv → ℝ × ℝ) (key : PP.Iv),
      (∃ q ∈ bs, q.2.1 = key) →
        ∃ q ∈ bs, q.2.1 = key ∧ setGates W ω o Z gt bs key = birthGate W ω o Z q := by
  intro bs
  induction bs with
  | nil => intro gt key h; obtain ⟨q, hq, -⟩ := h; exact absurd hq List.not_mem_nil
  | cons q bs ih =>
    intro gt key h
    show ∃ q' ∈ q :: bs, q'.2.1 = key ∧
      setGates W ω o Z (Function.update gt q.2.1 (birthGate W ω o Z q)) bs key = birthGate W ω o Z q'
    by_cases hb : ∃ q' ∈ bs, q'.2.1 = key
    · obtain ⟨q', hq', hk', he⟩ := ih _ key hb
      exact ⟨q', List.mem_cons_of_mem _ hq', hk', he⟩
    · push Not at hb
      obtain ⟨q0, hq0, he⟩ := h
      rcases List.mem_cons.mp hq0 with rfl | hq0
      · refine ⟨q0, List.mem_cons_self, he, ?_⟩
        rw [I1WAgree.setGates_of_not_mem W ω o Z bs _ key hb, ← he, Function.update_self]
      · exact absurd he (hb q0 hq0)

/-- **The register link.** Every core of the provider run at clock `k` is the `B`-interval of a birth `q` of a
clock `j < k`, and its stored gate is the gate of `q` read on the completed pass state of clock `j`. -/
theorem w4_link (r : RowKey) (R : Prov L) (cn : TabMode) (y : coords e → ℝ) :
    ∀ k, ∀ P ∈ (runR F par' γ L e r R cn y k).F.cores, ∃ j < k, ∃ q ∈ birthsAt (decH r.1) j,
      q.2.1 = P.iv ∧ (runR F par' γ L e r R cn y k).gt P.iv =
        birthGate (WT F par' γ (ofBox e y)) (ofBox e y) 0
          (FC.wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R cn y j)) q := by
  intro k
  induction k with
  | zero =>
    intro P hP
    exact absurd hP (by
      have h : (runR F par' γ L e r R cn y 0).F.cores = [] := rfl
      rw [h]; exact List.not_mem_nil)
  | succ k ih =>
    intro P hP
    have hcores : (runR F par' γ L e r R cn y (k + 1)).F.cores =
        (commitBs (cfg (WT F par' γ (ofBox e y)).par (runR F par' γ L e r R cn y k).Y.st.k)
          (runR F par' γ L e r R cn y k).F (birthsAt (decH r.1) k)).cores := rfl
    have hgt : (runR F par' γ L e r R cn y (k + 1)).gt =
        setGates (WT F par' γ (ofBox e y)) (ofBox e y) 0
          (FC.wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R cn y k))
          (runR F par' γ L e r R cn y k).gt (birthsAt (decH r.1) k) := rfl
    rw [hcores] at hP
    rw [hgt]
    by_cases hnew : ∃ q ∈ birthsAt (decH r.1) k, q.2.1 = P.iv
    · obtain ⟨q, hq, hqe, he⟩ := w4_setGates_of_mem (WT F par' γ (ofBox e y)) (ofBox e y) 0
        (FC.wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R cn y k)) (birthsAt (decH r.1) k)
        (runR F par' γ L e r R cn y k).gt P.iv hnew
      exact ⟨k, Nat.lt_succ_self k, q, hq, hqe, he⟩
    · push Not at hnew
      rw [I1WAgree.setGates_of_not_mem _ _ _ _ _ _ _ hnew]
      rcases I1WAgree.mem_cores_commitBs _ _ _ P hP with hold | ⟨q, hq, he⟩
      · obtain ⟨j, hj, q, hq, h1, h2⟩ := ih P hold
        exact ⟨j, by omega, q, hq, h1, h2⟩
      · exact absurd he.symm (hnew q hq)

/-- **W4c. `hg` of the own provider on the boxes `KzO ovRec`** (`HgOwnStmtR`, any family). A core `B` of the
register at clock `k` that meets the closure of a record booked in `KzO ovRec (k+1)` meets `KzO ovRec k` in
the guard of its birth `q` (clock `j < k`; `B ⊆ S`), so `q` is tested (ring guards miss every box), so its
gap test holds on `Dr''` and its gate is one. -/
theorem hgOwnR (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) :
    HgOwnStmtR F par' γ L e := by
  intro Cc θ0 β' Kc hL n r hne y hy hPair _hRec k hk i hi c hc hmeet
  have RR := QRS5P.rowReg hL hne hy
  have hcl := recClos_sub_KzO RR (ownAt F γ L e y) (fun _ _ => false) (QRS5R.ovRec F γ e y)
    (fun k hk' => hPair.span0 k hk') hk i hi
  obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hc
  obtain ⟨j, hjk, q, hq, hqB, hgt⟩ := w4_link r.1 (ownAt F γ L e y) (fun _ _ => false) y k P hP
  have hj : j < jOf F.par e := by omega
  have hBS : clip L P.iv ⊆ clip L q.2.2 := by
    obtain ⟨β, hβ, -, hqe⟩ := I1TAdm.mem_birthsAt.1 hq
    rw [← hqB, hqe]
    exact RS.clip_mono (RR.hA β hβ).2
  have hm : (clip L q.2.2 ∩
      QUGCeLeak.KzO F par' γ L e (QRS5R.ovRec F γ e y) r.1 y k).Nonempty := by
    obtain ⟨z, hz⟩ := hmeet
    rw [Finset.mem_inter] at hz
    exact ⟨z, Finset.mem_inter.2 ⟨hBS hz.1, hcl hz.2⟩⟩
  have hT := tested_of_meets_KzO (par' := par') (QRS5R.ovRec F γ e y) hq hj hm
  have hone := I1WAgree.birthGate_one par'.ϑ_one (gapOK_of_tested hy hT)
  show (_ : ℝ × ℝ).1 = 1
  rw [hgt, QUO2aRun.runR_own]
  exact hone

/-- `hgOwnR` at the generic family `F3g`. -/
theorem hgOwnR_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : QXFinal3.Par)
    (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) : HgOwnStmtR (QXFinal3.F3g Crec P q) par' γ L e :=
  hgOwnR _ par' γ L e

end W4

end QRS5O
