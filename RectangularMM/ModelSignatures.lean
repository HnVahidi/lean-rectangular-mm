module

public import RectangularMM

@[expose] public section

/-! Constructor signatures fix every field of the concrete model records in the
independent Challenge. Comparator cannot select inductive declarations directly.
These definitions add no assumptions or alternative semantics. -/

namespace RectangularMM.ModelSignatures

def CanonicalDND_LegalRound_constructor := @RectangularMM.CanonicalDND.LegalRound.mk
def Network_Program_constructor := @RectangularMM.Network.Program.mk
def Network_Program_Execution_constructor := @RectangularMM.Network.Program.Execution.mk
def MatrixAlgorithm_constructor := @RectangularMM.MatrixAlgorithm.mk
def NDNAlgorithmInstance_constructor := @RectangularMM.NDNAlgorithmInstance.mk
def DNDAlgorithmInstance_constructor := @RectangularMM.DNDAlgorithmInstance.mk
def DNDUpperBound_SquarePrimitive_constructor := @RectangularMM.DNDUpperBound.SquarePrimitive.mk
def DNDUpperBound_VectorAggregationPrimitive_constructor := @RectangularMM.DNDUpperBound.VectorAggregationPrimitive.mk
def SortingProtocol_Layer_constructor := @RectangularMM.SortingProtocol.Layer.mk
def NDNReduction_Oracle_constructor := @RectangularMM.NDNReduction.Oracle.mk
def DNDReduction_Oracle_constructor := @RectangularMM.DNDReduction.Oracle.mk
def ConditionalBounds_SquareProgram_constructor := @RectangularMM.ConditionalBounds.SquareProgram.mk
def ConditionalBounds_DNDInstance_constructor := @RectangularMM.ConditionalBounds.DNDInstance.mk

def ConditionalBounds_NDNInstance_constructor := @RectangularMM.ConditionalBounds.NDNInstance.mk

end RectangularMM.ModelSignatures
