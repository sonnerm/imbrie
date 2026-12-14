import imbrie.CrowdedLocal

noncomputable section
open MBL Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.CrowdedRun.Producer
open Prefix
variable {d : Setup} {L : ℕ}

inductive Deferred (d : Setup) (L : ℕ) where
  | zero
  | series (f : ℕ → List (R d L)) (base : ℕ)
  | rotate (gs : List (G d L)) (j : ℕ) (old : Deferred d L)
  | add (left right : Deferred d L)

def Deferred.value (u w : Disorder) : Deferred d L → Op L
  | .zero => 0
  | .series f base => ∑' k, Prefix.total (evalAt w (f (k+base)))
  | .rotate gs _ old => Prefix.conjugate (Prefix.total (evalAt w gs)) (old.value u w)
  | .add l r => l.value u w + r.value u w

def deferred (d : Setup) (mask : ℤ → Bool) (u : Disorder) (L N : ℕ) : ℕ → Deferred d L
  | 0 => .zero
  | j+1 =>
    let s := run d mask u L N j
    let i := inputs u (j+1) s
    .add (.rotate i.gs (j+1) (deferred d mask u L N j))
      (.series (correction u (j+1) i.gs i.off (i.diagonal++i.carry)) N)

def expansion (u : Disorder) (j : ℕ) (gs : List (G d L)) (xs : List (R d L)) (m : ℕ) :=
  (layer u j gs xs m).map (Occ.weighted (m.factorial : ℝ)⁻¹)

theorem expansion_eval (u w : Disorder) (j : ℕ) (gs : List (G d L)) (xs : List (R d L)) (m : ℕ) :
    evalAt w (expansion u j gs xs m) = RegularRun.expansion false (evalAt w gs) (evalAt w xs) m := by
  rw [RegularRun.expansion,← layer_eval u w j]
  simp [expansion,evalAt,Occ.weighted,List.map_map,Function.comp_def,RegularRun.factorialWeight]

def Deferred.openAt (u : Disorder) (M : ℕ) : Deferred d L → List (R d L) × Deferred d L
  | .zero => ([],.zero)
  | .series f b => ((List.range M).flatMap fun i => f (i+b),.series f (M+b))
  | .add a b =>
    let l := a.openAt u M
    let r := b.openAt u M
    (l.1++r.1,.add l.2 r.2)
  | .rotate gs j t =>
    let v := t.openAt u M
    let f := expansion u j gs v.1
    ((List.range M).flatMap f,.add (.series f M) (.rotate gs j v.2))

/-- Summability pertains to the original layer grouping, before any arity cut. -/
def Deferred.Converges (w : Disorder) : Deferred d L → Prop
  | .zero => True
  | .series f _ => Summable fun i => Prefix.total (evalAt w (f i))
  | .add l r => l.Converges w ∧ r.Converges w
  | .rotate _ _ t => t.Converges w

theorem expansion_series (u w : Disorder) (j : ℕ) (gs : List (G d L)) (xs : List (R d L)) :
    HasSum (fun m => Prefix.total (evalAt w (expansion u j gs xs m)))
      (Prefix.conjugate (Prefix.total (evalAt w gs)) (Prefix.total (evalAt w xs))) := by
  simp only [expansion_eval]
  apply RegularRun.expansion_sum

theorem finite_sum (w : Disorder) (M : ℕ) (f : ℕ → List (R d L)) :
    Prefix.total (evalAt w ((List.range M).flatMap f)) = ∑ i ∈ Finset.range M, Prefix.total (evalAt w (f i)) := by
  simpa [finiteWords,evalAt,List.map_flatMap] using Prefix.finite_total M (fun i => evalAt w (f i))

theorem deferred_spec (d : Setup) (mask : ℤ → Bool) (u w : Disorder) (L N k : ℕ) :
    let t := deferred d mask u L N k
    t.Converges w ∧ t.value u w = (Prefix.run d.χ d.n N mask d.γ w d.o L k).tail.value := by
  induction k with
  | zero => exact ⟨trivial,rfl⟩
  | succ j ih =>
    let v := run d mask u L N j
    let s := Prefix.run d.χ d.n N mask d.γ w d.o L j
    let i := inputs u (j+1) v
    have h := run_eval d mask u w L N j
    obtain ⟨di,ks,off,ge⟩ := inputs_eval u w (j+1) v s h.1 h.2
    have conv := (Prefix.correction_series (evalAt w i.gs) (0:Op L) (evalAt w i.off)
      (evalAt w (i.diagonal++i.carry))).summable
    refine ⟨⟨ih.1,?_⟩,?_⟩
    · change Summable fun m => Prefix.total (evalAt w (correction u (j+1) i.gs i.off (i.diagonal++i.carry) m))
      simpa only [correction_eval] using conv
    change Prefix.conjugate _ ((deferred d mask u L N j).value u w) + _ =
      Prefix.conjugate (Prefix.total (generators _ _ _ _ (j+1) s)) s.tail.value + _
    rw [ge,ih.2]; congr 1
    let c := s.regular.filter (select (j+1))
    let rest := (s.diagonal ++ c.map diagonalPart) ++ s.regular.filter fun x => !select (j+1) x
    change (∑' m, Prefix.total (evalAt w (correction u (j+1) i.gs i.off (i.diagonal++i.carry) (m+N)))) =
      ∑' m, Prefix.total (Prefix.correction (evalAt w i.gs) (c.map offPart) rest (m+N))
    apply tsum_congr
    intro m
    dsimp only [rest,c]
    rw [di,ks,off,correction_eval]
    simp [evalAt,i]


theorem open_exact (u w : Disorder) (M : ℕ) (t : Deferred d L) (hc : t.Converges w) :
    Prefix.total (evalAt w (t.openAt u M).1) + (t.openAt u M).2.value u w = t.value u w := by
  induction t with
  | zero => simp [Deferred.openAt,Deferred.value,evalAt]
  | series f b =>
    have hs := (summable_nat_add_iff (f := fun i => Prefix.total (evalAt w (f i))) b).mpr hc
    have h := hs.sum_add_tsum_nat_add M
    simpa only [Deferred.openAt,Deferred.value,finite_sum,Nat.add_assoc] using h
  | add a b ha hb =>
    simp only [Deferred.openAt,Deferred.value,evalAt,List.map_append,total_append]
    rw [← ha hc.1,← hb hc.2]; unfold evalAt; abel
  | rotate gs j t ih =>
    let v := t.openAt u M
    have h := expansion_series u w j gs v.1
    have eq := (h.summable.sum_add_tsum_nat_add M).trans h.tsum_eq
    simp only [Deferred.openAt,Deferred.value]
    change Prefix.total (evalAt w ((List.range M).flatMap _)) + (_ + _) = _
    rw [← add_assoc]
    have sum : Prefix.total (evalAt w ((List.range M).flatMap (expansion u j gs v.1))) +
        (∑' k, Prefix.total (evalAt w (expansion u j gs v.1 (k+M)))) = Prefix.conjugate (Prefix.total (evalAt w gs)) (Prefix.total (evalAt w v.1)) := by
      simpa only [finite_sum] using eq
    rw [sum,← Prefix.conjugate_add,ih hc]

end ImbrieModel.CrowdedRun.Producer
