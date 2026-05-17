package com.simulationmcmc.dlx

data class Item<C>(
    val col: C,
    val color: C? = null
)

typealias Row<C> = List<Item<C>>

data class Problem<C>(
    val primary: List<C>,
    val secondary: List<C> = emptyList(),
    val rows: List<Row<C>>
)

data class AssignmentSpec(
    val demands: List<String>,
    val resources: List<String>,
    val slots: List<String>,
    val resourceCapabilities: (String) -> List<String>,
    val demandRequirements: (String) -> List<String>,
    val available: (String, String) -> Boolean,
    val canSatisfy: (String, String) -> Boolean,
    val compatibilityColor: (String, String, String) -> String?
)

object AssignmentDLX {

    fun item(col: String, color: String? = null): Item<String> =
        Item(col, color)

    fun demandCol(demand: String): String =
        "Demand:$demand"

    fun resourceSlotCol(resource: String, slot: String): String =
        "ResourceSlot:$resource@$slot"

    fun capabilityCol(resource: String, capability: String): String =
        "Capability:$resource:$capability"

    fun requirementCol(demand: String, requirement: String): String =
        "Requirement:$demand:$requirement"

    fun rowForAssignment(
        demand: String,
        resource: String,
        slot: String,
        capabilities: List<String>,
        requirements: List<String>,
        compatColor: String?
    ): Row<String> {
        return listOf(
            item(demandCol(demand)),
            item(resourceSlotCol(resource, slot))
        ) +
                capabilities.map { cap ->
                    item(capabilityCol(resource, cap), compatColor)
                } +
                requirements.map { req ->
                    item(requirementCol(demand, req), compatColor)
                }
    }

    fun rowsForSpec(spec: AssignmentSpec): List<Row<String>> {
        return spec.demands.flatMap { demand ->
            spec.resources.flatMap { resource ->
                spec.slots.mapNotNull { slot ->
                    if (spec.available(resource, slot) &&
                        spec.canSatisfy(resource, demand)
                    ) {
                        rowForAssignment(
                            demand = demand,
                            resource = resource,
                            slot = slot,
                            capabilities = spec.resourceCapabilities(resource),
                            requirements = spec.demandRequirements(demand),
                            compatColor = spec.compatibilityColor(demand, resource, slot)
                        )
                    } else {
                        null
                    }
                }
            }
        }
    }

    fun problemForSpec(spec: AssignmentSpec): Problem<String> {
        return Problem(
            primary = spec.demands.map(::demandCol),
            secondary = emptyList(),
            rows = rowsForSpec(spec)
        )
    }
}

fun main() {
    val spec = AssignmentSpec(
        demands = listOf("Pencil", "Paper", "Glue"),
        resources = listOf("Michaels", "Walmart", "Target"),
        slots = listOf("Morning", "Afternoon"),
        resourceCapabilities = { resource ->
            when (resource) {
                "Michaels" -> listOf("Craft", "East")
                "Walmart" -> listOf("General", "West")
                "Target" -> listOf("General", "East")
                else -> emptyList()
            }
        },
        demandRequirements = { demand ->
            when (demand) {
                "Glue" -> listOf("Craft")
                else -> emptyList()
            }
        },
        available = { _, _ -> true },
        canSatisfy = { _, _ -> true },
        compatibilityColor = { _, resource, _ ->
            when (resource) {
                "Michaels" -> "East"
                "Walmart" -> "West"
                "Target" -> "East"
                else -> null
            }
        }
    )

    val problem = AssignmentDLX.problemForSpec(spec)

    println("Primary columns: ${problem.primary}")
    println("Rows: ${problem.rows.size}")
    problem.rows.forEach { println(it) }
}