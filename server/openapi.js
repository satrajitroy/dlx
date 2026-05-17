// server/openapi.js

export const openapiSpec = {
  openapi: "3.1.0",
  info: {
    title: "Verified Rocq DLX API",
    version: "0.1.0",
    description: "Rocq-extracted OCaml compiled through Melange to JS, exposed through Express/OpenAPI."
  },
  servers: [
    {
      url: "http://localhost:8082"
    }
  ],
  paths: {
    "/api/dlx/exports": {
      get: {
        operationId: "listRocqExports",
        summary: "List exported symbols from the generated Rocq/Melange JS module",
        tags: ["Debug"],
        responses: {
          "200": {
            description: "Exported symbols",
            content: {
              "application/json": {
                schema: {
                  type: "object",
                  required: ["exports"],
                  properties: {
                    exports: {
                      type: "array",
                      items: {
                        type: "string"
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
    },

    "/api/dlx/echo": {
      post: {
        operationId: "echoDlxInput",
        summary: "Temporary echo endpoint to test JSON body handling",
        tags: ["Debug"],
        requestBody: {
          required: true,
          content: {
            "application/json": {
              schema: {
                type: "object",
                additionalProperties: true
              }
            }
          }
        },
        responses: {
          "200": {
            description: "Echoed request",
            content: {
              "application/json": {
                schema: {
                  type: "object",
                  additionalProperties: true
                }
              }
            }
          }
        }
      }
    }
  }
};
