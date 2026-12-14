import imbrie.CrowdedPrefixTail
import imbrie.CrowdedSeries

noncomputable section
open MBL Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.CrowdedRun
open RecordStage.Words
open BoundedMBL.Interaction (hasSum_ad)
variable {d : Setup} {L : ℕ}

inductive Tail (d : Setup) (L : ℕ) where
  | prefix (p : Producer.Deferred d L)
  | series (f : ℕ → List (Word d.o L)) (start : ℕ)
  | rotate (gs : List (Word d.o L)) (t : Birth.Records.Clock) (old : Tail d L)
  | add (a b : Tail d L)

namespace Tail
def value (u w : Disorder) : Tail d L → Op L
  | .prefix p => p.value u w
  | .series f b => ∑' m, total w (f (m+b))
  | .rotate gs _ t => BlockStage.act (total w gs) (value u w t)
  | .add a b => value u w a + value u w b

def Converges (w : Disorder) : Tail d L → Prop
  | .prefix p => p.Converges w
  | .series f _ => Summable fun m => total w (f m)
  | .rotate _ _ t => t.Converges w
  | .add a b => a.Converges w ∧ b.Converges w

def expose (u : Disorder) (M : ℕ) : Tail d L → List (Word d.o L) × Tail d L
  | .prefix p =>
    let v := p.openAt u M
    (v.1.map (fun x => x.word u),.prefix v.2)
  | .series f b => ((List.range M).flatMap fun m => f (m+b),.series f (M+b))
  | .add a b =>
    let l := a.expose u M
    let r := b.expose u M
    (l.1++r.1,.add l.2 r.2)
  | .rotate gs t old =>
    let v := old.expose u M
    let f := Series.layer gs v.1 t
    ((List.range M).flatMap f,.add (.series f M) (.rotate gs t v.2))

theorem sum_layers (w : Disorder) (M : ℕ) (f : ℕ → List (Word d.o L)) :
    total w ((List.range M).flatMap f) = ∑ i ∈ Finset.range M, total w (f i) := by
  induction M with
  | zero => simp [total]
  | succ M ih => simp [List.range_succ,Series.append,ih,Finset.sum_range_succ]

theorem exp_layers (w : Disorder) (gs xs : List (Word d.o L)) (t : Birth.Records.Clock) :
    HasSum (fun m => total w (Series.layer gs xs t m)) (BlockStage.act (total w gs) (total w xs)) := by
  simpa only [Series.layer_total,BlockStage.act] using hasSum_ad (total w gs) (total w xs)

theorem expose_exact (u w : Disorder) (M : ℕ) (t : Tail d L) (hc : t.Converges w) :
    total w (t.expose u M).1 + (t.expose u M).2.value u w = t.value u w := by
  induction t with
  | «prefix» p =>
    simpa [expose,value,total,Producer.evalAt,Prefix.total,List.map_map,Function.comp_def,Occ.word,Occ.record] using
      Producer.open_exact u w M p hc
  | series f b =>
    have h := (summable_nat_add_iff (f := fun i => total w (f i)) b).mpr hc
    simpa only [expose,value,sum_layers,Nat.add_assoc] using h.sum_add_tsum_nat_add M
  | add a b ha hb =>
    simp only [expose,value,Series.append]
    rw [← ha hc.1,← hb hc.2]; abel
  | rotate gs t old ih =>
    let v := old.expose u M
    have h := exp_layers w gs v.1 t
    have eq := (h.summable.sum_add_tsum_nat_add M).trans h.tsum_eq
    change total w ((List.range M).flatMap (Series.layer gs v.1 t)) +
      ((∑' m, total w (Series.layer gs v.1 t (m+M))) + BlockStage.act (total w gs) (v.2.value u w)) =
      BlockStage.act (total w gs) (old.value u w)
    rw [sum_layers,← add_assoc,eq]
    change Prefix.conjugate _ _ + Prefix.conjugate _ _ = Prefix.conjugate _ _
    rw [← Prefix.conjugate_add,ih hc]

theorem prefix_open_converges (u w : Disorder) (M : ℕ) (t : Producer.Deferred d L) (h : t.Converges w) :
    (t.openAt u M).2.Converges w := by
  induction t with
  | zero | series => exact h
  | add a b ha hb => exact ⟨ha h.1,hb h.2⟩
  | rotate gs j t ih => exact ⟨(Producer.expansion_series ..).summable,ih h⟩

theorem expose_converges (u w : Disorder) (M : ℕ) (t : Tail d L) (hc : t.Converges w) :
    (t.expose u M).2.Converges w := by
  induction t with
  | «prefix» p => exact prefix_open_converges u w M p hc
  | series => exact hc
  | add a b ha hb => exact ⟨ha hc.1,hb hc.2⟩
  | rotate gs j old ih => exact ⟨(exp_layers ..).summable,ih hc⟩

end Tail
end ImbrieModel.CrowdedRun
