-- Adapted for WA0Beeper from YesMetaZFC. See Foundation/NOTICE.
import WA0Beeper.Foundation.Logic.Semantics
import WA0Beeper.Foundation.Logic.Theory.Basic

/-!
# 闭句理论的 Tarski 语义

理论只包含闭句。每个闭句都在唯一的空环境中解释。
-/

namespace YesMetaZFC
namespace Logic
namespace FirstOrder

universe u v w x

namespace Formula

/-- 闭句在结构中为真。 -/
def TrueIn {σ : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} σ) (sentence : Sentence σ) : Prop :=
  satisfies (Env.empty (M := M)) sentence

end Formula

namespace Theory

/-- 结构满足理论中的全部闭句。 -/
def Models {σ : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} σ) (T : Theory σ) : Prop :=
  ∀ sentence, T sentence → sentence.TrueIn M

end Theory
end FirstOrder
end Logic
end YesMetaZFC
