package com.simulationmcmc.dlx

object GeneratedAssignmentDLX {

    fun generatedNames(prefix: String, n: Int): List<String> =
        (1..n).map { "$prefix$it" }

    fun generatedSpec(
        nDemands: Int,
        nResources: Int,
        nSlots: Int,
        nCaps: Int,
        nReqs: Int
    ): AssignmentSpec {
        val demands = generatedNames("demand", nDemands)
        val resources = generatedNames("resource", nResources)
        val slots = generatedNames("slot", nSlots)
        val caps = generatedNames("cap", nCaps)
        val reqs = generatedNames("req", nReqs)

        return AssignmentSpec(
            demands = demands,
            resources = resources,
            slots = slots,

            resourceCapabilities = { resource ->
                if (resource in resources) caps else emptyList()
            },

            demandRequirements = { demand ->
                if (demand in demands) reqs else emptyList()
            },

            available = { _, _ -> true },
            canSatisfy = { _, _ -> true },
            compatibilityColor = { _, _, _ -> null }
        )
    }

    fun generatedAssignmentProblem(
        nDemands: Int,
        nResources: Int,
        nSlots: Int,
        nCaps: Int,
        nReqs: Int
    ): Problem<String> =
        AssignmentDLX.problemForSpec(
            generatedSpec(
                nDemands,
                nResources,
                nSlots,
                nCaps,
                nReqs
            )
        )
}

fun main() {
    val problem =
        GeneratedAssignmentDLX.generatedAssignmentProblem(
            nDemands = 5,
            nResources = 4,
            nSlots = 3,
            nCaps = 2,
            nReqs = 2
        )

    println(problem.primary)
    println("Rows: ${problem.rows}")
}
