import imbrie.I1WPass

/-!
# I1WHerm: W12 Hermiticity predicate and step lemmas

Source: `imbrie/i1_structure.md` §2 **W12** (l.59–64, proof 4.6: every record Hermitian, every generator
skew, every atom and table Hermitian, `U` unitary).

* `HermSt X`: the Hermitian clauses of `PX.J0` (records, pending records, atoms).
* Pass helpers: `herm_comm`, `herm_real_smul`, `herm_conj`, `foldl_comm_herm`, `Ahat_skew`,
  `Aghat_skew`, `D_herm`, `goff_herm`.
* Strong step: `herm_out` (every `PW.GData.out` keeps `HermSt`), `hermSt_of_j0`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1WHerm

open MBL ImbrieModel PX PX.PW I1WPass

variable {L : ℕ}

/-- **Hermiticity of the operators of a state** (the clauses of `PX.J0` that W12 is about). -/
structure HermSt (X : State L) : Prop where
  ord : ∀ i, star (X.ord.entry i).op = (X.ord.entry i).op
  pend : ∀ q, star (X.pend.entry q).op = (X.pend.entry q).op
  atom : ∀ j, star (X.atom j).op = (X.atom j).op

theorem herm_comm {A Y : Op L} (hA : star A = -A) (hY : star Y = Y) :
    star (PX.comm A Y) = PX.comm A Y := by
  unfold PX.comm
  rw [star_sub, star_mul, star_mul, hA, hY, mul_neg, neg_mul, sub_neg_eq_add, neg_add_eq_sub]

theorem herm_real_smul (c : ℝ) {Y : Op L} (hY : star Y = Y) :
    star (((c : ℝ) : ℂ) • Y) = ((c : ℝ) : ℂ) • Y := by
  rw [star_smul, hY, Complex.star_def, Complex.conj_ofReal]

theorem herm_conj (T F : Op L) (hF : star F = F) : star (T * F * star T) = T * F * star T := by
  rw [star_mul, star_mul, star_star, hF, mul_assoc]

theorem foldl_comm_herm {α : Type*} (a : α → Op L) (ha : ∀ t, star (a t) = - a t) :
    ∀ (l : List α) (Y : Op L), star Y = Y → star (l.foldl (fun Y t => PX.comm (a t) Y) Y) =
      l.foldl (fun Y t => PX.comm (a t) Y) Y := by
  intro l
  induction l with
  | nil => intro Y hY; exact hY
  | cons t l ih => intro Y hY; exact ih _ (herm_comm (ha t) hY)

section Pass
variable (P : Params) (X : State L) (π : Prim X)

theorem Ahat_skew (i : X.ord.idx) (t : ShellIx X.aIdx) :
    star (Ahat P X π i t) = - Ahat P X π i t := real_smul_skew _ (π.A_skew i t)

theorem Aghat_skew (i : X.ord.idx) : star (Aghat P X π i) = - Aghat P X π i :=
  sum_skew _ _ fun t _ => Ahat_skew P X π i t

theorem D_herm (hX : HermSt X) : star X.D = X.D := by
  unfold State.D
  rw [star_sum]
  exact Finset.sum_congr rfl fun j _ => hX.atom j

theorem goff_herm (hX : HermSt X) (hπ : ∀ i, star (π.gd i) = π.gd i) (i : X.ord.idx) :
    star (goff X π i) = goff X π i := by
  unfold goff
  rw [star_sub, hX.ord i, hπ i]

end Pass

/-- **Every strong step keeps every operator Hermitian** (any step datum: carried records are
conjugated, new tables are conjugated sums of assigned items). -/
theorem herm_out {Z : GState L} (g : GData Z) (hZ : HermSt Z.st) : HermSt g.outSt := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rcases i with i | q
    · exact herm_conj _ _ (hZ.ord i)
    · exact herm_conj _ _ (hZ.pend q.1)
  · intro q
    exact herm_conj _ _ (hZ.pend q.1)
  · intro j
    rcases j with j | τ
    · exact hZ.atom j.1
    · show star (g.toStrongData.Ftab τ) = g.toStrongData.Ftab τ
      unfold StrongData.Ftab
      refine herm_conj _ _ ?_
      unfold StrongData.Atab
      rw [star_add, star_sum, tsum_star]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => hZ.atom j
      · refine tsum_congr fun q => ?_
        split_ifs
        · exact hZ.pend q
        · exact star_zero _

theorem hermSt_of_j0 {ω : Disorder} {o : ℤ} {X : State L} (h : J0 ω o X) : HermSt X :=
  ⟨fun i => (h.ord i).1, fun q => (h.pend q).1, fun j => h.atom_herm j⟩

end I1WHerm
